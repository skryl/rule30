import Rule30.CompassQueueFlareMillSocket

/-!
Either the output launches one canonical ten-bit profile or all
nontrivial edits leave a permanent shield. Any lower receiver in
the protected background keeps its original phase in the latter case.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
open Center.Reverse (word)
open Packet (Has evolve)
set_option Elab.async false

variable {x : Row} {k n m t : Nat} {z a b c : Bool} {j : Int}

set_option maxHeartbeats 2000000 in
private theorem goes : ∀ z a b c : Bool,output z a b c=true →
    (signal z a b c >>> 18)%2^10=320 ∧
    ∀ i : Fin 18,(signal z a b c).testBit i.val=bit (29+↑i.val) := by
  decide +kernel

theorem Open.send (h : Open x k) (e : output z a b c=true) :
    Cut.PulseAt (run (change (load x k z a b) k c) 18) (base k) false := by
  have u := (h.amended z a b c).after 18 (m:=28) (by decide)
  have w := goes z a b c e
  constructor
  · intro i l
    by_cases p : i<base k-18
    · rw [Cut.baseRun (h.before z a b c) 18 _ (by omega)]
      exact same (by omega)
    let q : Fin 18 := ⟨(i-(base k-18)).toNat,by omega⟩
    have f := u q.val (by omega)
    rw [show base k-36+↑(18:Nat)+↑q.val=i by unfold q;dsimp;omega] at f
    rw [←f,show 47+(i-base k)=29+↑q.val by unfold q;dsimp;omega]
    exact w.2 q
  rw [Cut.chip u (r:=18) (by omega) (by decide)]
  exact w.1

theorem Open.flight (h : Open x k) (e : output z a b c=true) (t : Nat) :
    Wave (run (change (load x k z a b) k c) (18+t)) (site (22*k)) t := by
  have w := h.send e
  have v : Wave (run (change (load x k z a b) k c) 18) (base k) 0 := by
    rw [Wave,show center (base k) 0=base k by simp [center]]
    refine ⟨w.1,?_⟩
    rw [←Port.shrink _ _ 10 5 (by decide),w.2]
    decide
  rw [run_add,show site (22*k)=base k by unfold site base;omega]
  simpa only [Nat.zero_add] using v.run t

theorem Open.landed (h : Open x k) (e : output z a b c=true) :
    Cut.PulseAt (run (change (load x k z a b) k c) (18+572*k)) 9 false := by
  have w := (h.send e).flight (22*k)
  rw [←run_add,show 26*(22*k)=572*k by omega,
    show base k-13*↑(22*k:Nat)=9 by unfold base;omega,
    decide_eq_false (by omega : (22*k)%2≠1),Bool.false_xor] at w
  exact w

def touched (a b c : Bool) := a || b || c

set_option maxHeartbeats 2000000 in
private theorem stays : ∀ z a b c : Bool,output z a b c=false → touched a b c=true →
    let u := evolve (amended z a b c) 1
    (Flare.shield 6).testBit ((u >>> 45)%512)=true ∧
    ∀ i : Fin 11,u.testBit (34+i.val)=bit (18+39*6+(↑i.val-11)) := by
  decide +kernel

theorem Open.lock (h : Open x k) (e : output z a b c=false) (v : touched a b c=true) :
    Cut.Locked (slide (run (change (load x k z a b) k c) 1) (base k+4)) 6 := by
  have w := (h.amended z a b c).after 1 (m:=62) (by decide)
  have d := stays z a b c e v
  constructor
  · intro i l
    rw [slide]
    by_cases g : i< -5
    · rw [Cut.baseRun (h.before z a b c) 1 _ (by omega)]
      exact same (by omega)
    obtain ⟨j,rfl⟩ : ∃ j : Nat,i=↑j-5 := ⟨(i+5).toNat,by omega⟩
    rw [show ↑j-5+(base k+4)=base k-36+↑(1:Nat)+↑(34+j:Nat) by omega,←w _ (by omega)]
    have f := d.2 ⟨j,by omega⟩
    dsimp only at f
    rw [f]
    exact same (by omega)
  rw [slideWord,Cut.chip w (r:=45) (by omega) (by decide)]
  exact d.1

theorem Open.keep (h : Open x k) (e : output z a b c=false) (v : touched a b c=true)
    (l : j<base k+10) (t : Nat) :
    run (change (load x k z a b) k c) (1+t) j=bit (38+j+39*↑(16+t:Nat)) := by
  have u := (h.lock e v).keep (by decide) t
  rw [slideRun,←run_add] at u
  have g := u.1 (j-(base k+4)) (by omega)
  rw [slide,Int.sub_add_cancel] at g
  rw [g]
  exact same (by unfold base;omega)

theorem Open.again (h : Open x k) (e : output z a b c=false) (v : touched a b c=true)
    (l : m<k) (t : Nat) :
    Open (run (change (load x k z a b) k c) (11*t+7)) m := by
  intro j p
  rw [show 11*t+7=1+(11*t+6) by omega,h.keep e v (by unfold base at *;omega)]
  exact same (by unfold base;omega)

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Mill.Socket
