# A merge brought a branch's commits and left out its changes

## What happened
A merge of cl-quits (6be26028e) carried phase-cl-pathact's commits (c181ef7e9, a0c3ac1a5) in its history while its tree did not have their changes. Git takes such commits
as merged, so a later merge of phase-cl-pathact would have dropped its work without a conflict. cl-quits saw it before anything was built on it.

## Root cause
A merge was made from a head that had merged the branch and then taken its changes out of the tree. The handover looked at the tree (it verified) and not at which branches
the history claimed.

## Fix
phase-cl-acts2 was rebuilt from the commit before that merge, by cherry-picks and a merge of a clean cl-quits head (c73bd925e), and pushed fast-forward. The other
branch, claude/http3-assembly-acts-verification-m2xxxe up to 7ddcaed63, keeps the bad history and must not be merged.

## Guard
Before taking a merge from another session, compare `git log --oneline HEAD..THEIRS` with the branches its message names: a commit of a branch it does not name is a reason to ask.
