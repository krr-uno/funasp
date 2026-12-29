% Select items such that their total value is as large as possible and their total
% weight does not exceed the capacity.
%
% weight\1 and value\1 are functions of funasp, and total is an integer variable
% of clingcon. Based on examples/knapsack of clingcon.

#const capacity = 10.

item(1..5).
&int { weight\1, value\1 }.
weight(1) := 2.    value(1) := 3.
weight(2) := 3.    value(2) := 4.
weight(3) := 4.    value(3) := 5.
weight(4) := 2.    value(4) := 2.
weight(5) := 5.    value(5) := 6.

{ select(I) } :- item(I).

&sum { weight(I) : select(I) } <= capacity.
&sum { value(I) : select(I) } = total.
&minimize { -1*total }.

#show select/1.
