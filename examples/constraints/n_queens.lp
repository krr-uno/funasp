% Place n queens on a board of size n*n such that they do not attack each other.
%
% row(C) is an integer variable of clingcon: the row of the queen in column C.
% Based on examples/n-queens of clingcon.

#const n = 8.

column(1..n).

&dom { 1..n } = row(C) :- column(C).

% The queens are in different rows and on different diagonals.
&distinct { row(C)   : column(C) }.
&distinct { row(C)-C : column(C) }.
&distinct { row(C)+C : column(C) }.

#show.
