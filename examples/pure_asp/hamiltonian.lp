{ next(X,Y) : edge(X,Y) } = 1 :- vertex(X).
start(W) :- W = #min{ X : vertex(X) }.
visited(Y) :- start(X), next(X,Y).
visited(Y) :- visited(X), next(X,Y).
:- vertex(X), not visited(X).

#show next/2.

edge(a,b; a,d; b,c; b,e; c,a; d,f; e,d; f,c; f,e).
edge(X,Y) :- edge(Y,X).
vertex(X) :- edge(X,_).
vertex(X) :- edge(_,X).
