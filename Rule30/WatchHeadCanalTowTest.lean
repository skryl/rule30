import Rule30.WatchHeadCanalTowRepair

/-! The alarm sees the actual two moving cells. For every
possible replacement of just those two cells at the scheduled
tick, keep the entire previous history and run onward normally. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
open Quick.Seven.Library

def replace (j : Int) (a b : Bool) (x : Row) : Row := fun i =>
  if i=j+2 then a else if i=j then b else x i

def history (t n : Nat) (x : Row) (a b : Bool) (u : Nat) :=
  if u<t then run (stage t n x) u
  else run (replace (port t n) a b (run (stage t n x) t)) (u-t)

theorem Ready.substitute {x : Row} {j : Int} {a b : Bool}
    (h : Ready x j a b) (c d : Bool) : Ready (replace j c d x) j c d := by
  constructor
  · intro i hi
    rw [replace,if_neg (by omega),if_neg (by omega),h.lower i hi]
  · intro i hi
    rw [replace,if_neg (by omega),if_neg (by omega),h.patch i hi]
  intro i hi
  rw [replace,←h.east i hi]
  simp only [show (j+↑i=j+2) ↔ i=2 by omega,show (j+↑i=j) ↔ i=0 by omega]
  exact (show ∀ i : Fin 12,(pins c d).testBit i.val=
    if i.val=2 then c else if i.val=0 then d else (pins a b).testBit i.val by
      cases a <;> cases b <;> cases c <;> cases d <;> decide +kernel) ⟨i,hi⟩

variable {x : Row} {t n : Nat} {a b : Bool}
def arrives (t n : Nat) := t+(155+65*hops t n)

theorem ordinary (g : Packet.Has (run x t) (port t n) 12 (pins a b)) (u : Nat) :
    history t n x a b u=run (stage t n x) u := by
  have h := (ready t n x g).contacts
  rw [history]
  split
  · rfl
  have e : replace (port t n) a b (run (stage t n x) t)=run (stage t n x) t := by
    funext i
    rw [replace]
    split
    · rename_i l;rw [l,h.1]
    split
    · rename_i l;rw [l,h.2]
    rfl
  rw [e,←run_add,Nat.add_sub_of_le (by omega)]

theorem diagnostic (g : Packet.Has (run x t) (port t n) 12 (pins a b)) (c d : Bool) :
    if c || d then ∀u,¬Steer.alarm.fires (history t n x c d u)
    else Steer.alarm.fires (history t n x c d (arrives t n)) ∧
      ∀u<arrives t n,¬Steer.alarm.fires (history t n x c d u) := by
  have r := route ((ready t n x g).substitute c d) (length t n).1
  rw [sent] at r
  split at r
  · rename_i p
    rw [if_pos p]
    intro u
    rw [history]
    split
    · exact quiet t n x _ (by omega)
    exact fun f => r ⟨_,f⟩
  rename_i p
  rw [if_neg p]
  constructor
  · rw [history,arrives,if_neg (by omega),Nat.add_sub_cancel_left]
    exact r.1
  intro u hu
  rw [history]
  split
  · exact quiet t n x _ (by omega)
  exact r.2 _ (by unfold arrives at hu;omega)

theorem genuine (g : Packet.Has (run x t) (port t n) 12 (pins a b)) :
    if a || b then ¬Steer.alarm.eventually (stage t n x)
    else lead (stage t n x) (arrives t n) := by
  have r := diagnostic g a b
  simp only [ordinary g] at r
  split at r
  · rename_i p
    rw [if_pos p]
    rintro ⟨u,f⟩
    exact r u f
  rename_i p
  rw [if_neg p]
  exact r

end Rule30.Rotor.Front.Pair.Compass.Queue.Tower.Sentry.Canal.Tow
