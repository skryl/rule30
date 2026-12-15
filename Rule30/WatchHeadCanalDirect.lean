import Rule30.WatchHeadCanalReach

/-! Fixed patches for two direct tap tests. In each pair a
single initial Queue cell varies. The inspection tick is a
genuine command boundary in the positive history. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct

inductive Kind | prior | child
  deriving DecidableEq, Repr
open Kind

def time : Kind → Nat
  | prior => 514
  | child => 98
def size : Kind → Nat
  | prior => 103
  | child => 25
def tap : Kind → Nat
  | prior => 3740
  | child => 958
def pin : Kind → Nat
  | prior => 3740
  | child => 963
def input : Kind → Nat
  | prior => 0x3128eab24ae893b5f23d15cae578c2179508f5ab1d955c0e92fef5ad74b5762654c7ced0353052d55603bb6d13bf720234178b4c017566d15b11d3bf5e963a499b5bd1725542a7153f8028446212dcfe63d4da7032c408eebf02b250111bc3c6f746b45a6818daccc725246efdf1c69a987110b6071b1f2a76affd95782d3bd5f66f0b823709ecd71ae0487c949d0ee4bac32ada58c4637268d62e7191447c374870942c26d20d3df639766cf2da644ffb3ae2a1ae7c8b0ebe077133a58d6b85617faf5e48773ad6451dc1fc85a5b5770735c76e0e2fb2290f49b4ac8c0d1ab73d2299df4e0726acc8e245b427e72bf9065435affb13b04ece3de2bee51af8455d628232659b9c2d191dd5f900ff5dd3d6a4dcc6fd891760c4bf7d74d879288c1471540ee583c01dad6bafb4e69e3d78f4b21e7e207b509087d667cd3b061b3495aa59a8d67c5056af411b84d06253c47483ff5d9f52701b5892de514861a3022338509c33b02f1acbeba2ce90f3c6333a63bfc9fbda71617080528f754939eb7dfb9f9d0a9f357a4d19f6c5984cc4cf62b828ca1a48f1b5900ff7bc369845f39d2976760e72f789c989cf086f3f6f38ce50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c
  | child => 0x492a0730ed846cf86fc26ac1dfa55e4a7f8c9e9ba5f29722ad31069a368205f825f08c13058c15a20987f2dfe051b1248be52ae9527d6891341256bcc361bae013717b068fdecfb5969896e13d3b221679a9d9854e50e090e6b9ec98fc9d4713f683f2b4de09620f4ba18f9b88bc5968746ec367964b51329c
def fuel (q : Kind) (b : Bool) := if b then input q else input q ^^^ 2^(pin q-1)
def board (q : Kind) (n : Nat) (b : Bool) := lay (site n) 0 (fuel q b)
def stop : Kind → Nat
  | prior => 88
  | child => 23
def low : Kind → Nat
  | prior => 0xc81bea20180a72a58075720163ba2f09a2a30093852a3dfcdcbdff5d858dd7f98ba2a651f51b1789c57a9b8a6845b7b732d6779872a35941d56f005178c6f6f4ca7354f1bab5c008f35ef009dc3de1204974
  | child => 0x229066f78b33197a73f4a58cc36a614
def phase : Kind → Nat
  | prior => 23
  | child => 10
def high : Kind → Nat
  | prior => 0xbce4fc8+2^30*0x641
  | child => 0xbce4fc8+2^30*0x201
def rate : Kind → Nat
  | prior => 29
  | child => 3

private def endpoint (q : Kind) (b : Bool) :=
  if b then Reach.arrives (size q) 8 (high q)
  else Reach.arrives (stop q) (phase q) (low q)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private theorem checked (q : Kind) (b : Bool) :
    inspect (endpoint q b) (time q) 0 (fuel q b)=true := by
  cases q <;> cases b <;> decide +kernel

variable (q : Kind) (n : Nat) (b : Bool)

theorem pulse : run (board q n true) (time q)=lay (site (n+size q)) 8 (high q) := by
  rw [show site (n+size q)=site n+41*↑(size q) by unfold site;omega]
  exact (Reach.arrived (k:=size q) (t:=8) (z:=high q) (checked q true) _).2

theorem lock : run (board q n false) (time q)=lay (site (n+stop q)) (phase q) (low q) := by
  rw [show site (n+stop q)=site n+41*↑(stop q) by unfold site;omega]
  exact (Reach.arrived (k:=stop q) (t:=phase q) (z:=low q) (checked q false) _).2

theorem dark (i : Nat) (e : i<time q) :
    ¬Watched.alarm.fires (run (board q n b) i) := by
  have h := (inspected (checked q b) (site n)).1.dark n i e
  rw [site,Int.sub_self] at h
  exact fun g => h ((atZero _).mp g)

theorem single :
    board q n false=flip (board q n true) (site n+↑(pin q)) := by
  have p : 1≤pin q := by cases q <;> decide
  rw [board,board,show site n+↑(pin q)=site n+1+↑(pin q-1:Nat) by omega,complement]
  rfl

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Direct
