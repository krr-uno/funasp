% Replace each letter by a different digit such that SEND + MORE = MONEY.
%
% The letters are integer variables of clingcon.
% Based on examples/send-more-money of clingcon.

letter(s;e;n;d;m;o;r;y).

&dom { 0..9 } = L :- letter(L).
&distinct { L : letter(L) }.

&sum {           1000*s + 100*e + 10*n + d
     ;           1000*m + 100*o + 10*r + e
     } = 10000*m + 1000*o + 100*n + 10*e + y.

% Numbers do not start with zero.
&sum { s } != 0.
&sum { m } != 0.

#show.
