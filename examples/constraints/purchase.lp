% Buy machines with enough capacity for n users. The price is most important.
% Among the cheapest solutions, one with as few machines as possible is selected.
%
% capacity\1 and price\1 are functions of funasp. buy(M), the number of machines
% of type M to buy, is an integer variable of clingcon.
% Based on examples/priorities of clingcon.

#const n = 70.

machine(small;medium;large).
&int { capacity\1, price\1 }.
capacity(small)  := 10.    price(small)  := 2.
capacity(medium) := 30.    price(medium) := 6.
capacity(large)  := 50.    price(large)  := 11.

&dom { 0..n } = buy(M) :- machine(M).
&sum { capacity(M)*buy(M) : machine(M) } >= n.

% The factor is larger than any number of machines, so the price comes first.
&minimize { 1000*price(M)*buy(M) + buy(M) : machine(M) }.

#show.
