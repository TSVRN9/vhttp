# The statement counted an answer got before its challenge was sent

## What was wrong
`master::progress::challenged(h, a, n, x, true)` asked whether the data of the PATH_CHALLENGE that act `n` sent had *ever* been in a
PATH_RESPONSE of the life. RFC 9000 §8.2.3 takes a response as an answer when it holds the data "that was sent in a previous
PATH_CHALLENGE frame". A client that sends the response first (the data is random, so only by repeating a draw) made the statement
call a later challenge answered: our server, which matches a response against the challenges it has out, was then refused for going
on waiting (it asks again, or lets the path fail).

`validated` and `carried_full` already order answer and challenge (`pathact`); `challenged` was the one reading left.

## Why no test or critic saw it
The histories the critics build send each challenge before its response. The proof of the road step met it: it needed, as a premise,
that no challenge sent has a response among the frames got before (`road_units::sends_calm`), which nothing could prove.

## Fix
`challenged` compares how often the response came by act `n` with how often it has come (`answers_since`).
`critic::early_answer::lemma_answer_before_challenge_rejects` shows both sides. `quiet` and `calm` lose their condition on a
datagram sent, and `sends_calm` is gone.

## Class
A clause that asks "has Y answered X" over a set of frames got, not over the frames got since X. Ask of every such reading in the
statement from which act it counts.
