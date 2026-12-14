import Rule30.WatchBankPoll

/-!
A predicate over both original operands either reports or clears
the register and resumes after exactly 100 ticks. Both the delay
and the rest of the program are unconstrained.
-/
namespace Rule30.Watched.Control.Store.Banks

open Gates (Op result)

def arm (g : Op) := [95-time g,3]

def test (g : Op) (cs : List Nat) := poll g++(arm g++cs)

def afterTest (g : Op) (x : Nat) : Nat :=
  let z := feed (plan (poll g)) x
  act 3 (act (95-time g) z) >>> 1

theorem cost (g : Op) (cs : List Nat) :
    (plan (test g cs)).length=100+(plan cs).length := by
  have p := (times g).2
  rw [test,Replay.charge,Replay.charge,arm,Replay.cost,
    show (plan [3]).length=4 by decide]
  unfold time at *
  omega

theorem decide_at (g : Op) {x : Nat} {m q : Bool} (h : Tagged x m q) (cs : List Nat) :
    let s := launch (test g cs) x
    if result g q m then First s (time g)
    else Held (afterTest g x) false ∧ Gap s 100 (input cs (afterTest g x)) := by
  obtain ⟨k,t⟩ := poll_value g h (arm g++cs)
  dsimp only
  cases u : result g q m <;> rw [u] at t
  · let y := feed (plan (poll g)) x
    let v := 41-time g
    have e := (times g).2
    have d : 95-time g=v+54 := by unfold v;omega
    obtain ⟨a,b⟩ := clear_word cs (tick false y) v
    have j := jump ((95-time g)::3::cs) y t
    rw [show focus ((95-time g)::3::cs)=95-time g by rfl,
      show rest ((95-time g)::3::cs)=3::cs by rfl,
      show act (95-time g) y=high (v+54) (tick false y) by rw [d];rfl] at j
    have f : Gap (launch (test g cs) x) (time g+(95-time g+1)+4)
        (input cs (act 3 (high (v+54) (tick false y)) >>> 1)) := (k.trans j).trans b
    rw [show time g+(95-time g+1)+4=100 by omega] at f
    have r : afterTest g x=act 3 (high (v+54) (tick false y)) >>> 1 := by
      unfold afterTest
      rw [d];rfl
    rw [r]
    exact ⟨a,f⟩
  exact k.report ((gate _ _).mpr t)

def circuit (g : Op) (a b : Bool) (n : Nat) (cs : List Nat) (w : Nat) :=
  begin a b (hold (2*n) (test g cs)) w

theorem result_at (g : Op) (a b : Bool) (n w : Nat) (cs : List Nat) :
    let s := circuit g a b n cs w
    if result g (a ^^ b) (!a) then First s (6000+8*n+time g)
    else ∃ v, Held v false ∧ Gap s (6000+8*n+100) (input cs v) := by
  obtain ⟨h,k⟩ := enter a b (hold (2*n) (test g cs)) w
  obtain ⟨p,j⟩ := h.delay n (test g cs)
  have t := decide_at g p cs
  dsimp only
  cases e : result g (a ^^ b) (!a) <;> rw [e] at t
  · have z : Held (afterTest g (later (routed a b w) n)) false ∧
        Gap (launch (test g cs) (later (routed a b w) n)) 100
          (input cs (afterTest g (later (routed a b w) n))) := t
    exact ⟨_,z.1,(k.trans j).trans z.2⟩
  exact (k.trans j).completes (n:=time g) t

theorem verdict_at (g : Op) (a b : Bool) (n w : Nat) :
    let s := circuit g a b n probe w
    if result g (a ^^ b) (!a) then First s (6000+8*n+time g)
    else ¬ alarm.eventually s := by
  have p := result_at g a b n w probe
  cases e : result g (a ^^ b) (!a) <;> rw [e] at p
  · have z : ∃ v, Held v false ∧ Gap (circuit g a b n probe w)
        (6000+8*n+100) (input probe v) := p
    obtain ⟨v,h,t⟩ := z
    exact mt t.eventual.mp (skip h.value)
  exact p

end Rule30.Watched.Control.Store.Banks
