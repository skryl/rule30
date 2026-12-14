import Rule30.WatchVaultCycle

/-!
Intervention checks for the two legs of the transfer. A diagnostic
copy changes either a stored cell or the actual AND cell. The
original evolution uses no changes. Both paths restore exactly the
same left continuation.
-/
namespace Rule30.Watched.Control.Motion.Vault

open Store FeedRail

theorem framed_flip (z : Row) (t w : Nat) (i : Int) :
    Watched.flip (frame z t w) i=shift w (Watched.flip (run z t) (i-↑w)) := by
  funext j
  simp [frame,Watched.flip,shift]

theorem cell (p : Rail) (x : Nat) (b : Bool) :
    (if b then Watched.flip (build p x) 47 else build p x)=
      build p (if b then x ^^^ 2^46 else x) := by
  cases b
  · rfl
  exact Fifteen.toggle p 0 x 46

theorem change {x : Nat} (h : Slot.zero.pattern.has x) :
    Slot.changed.pattern.has (x ^^^ 2^46) := (Fifteen.changed h 46).trans rfl

theorem toggle (p : Rail) (x : Nat) :
    Watched.flip (build p x) 47=build p (x ^^^ 2^46) := cell p x true

theorem switch {x : Nat} (h : View.low.pattern.has x) :
    View.switched.pattern.has (x ^^^ 2^50) := (Fifteen.changed h 50).trans rfl

theorem alternate (p : Rail) (x : Nat) :
    Watched.flip (build p x) 51=build p (x ^^^ 2^50) :=
  Fifteen.toggle p 0 x 50

theorem input (p : Rail) (n : Nat) :
    Watched.flip (build p (encode false n)) 47=build p (encode true n) := by
  rw [toggle]
  have a := change (encoded false n).1
  have b : (encode false n ^^^ 2^46) >>> 74=n := by
    rw [Nat.shiftRight_xor_distrib,show 2^46 >>> 74=0 by decide,Nat.xor_zero,
      Nat.shiftRight_eq_div_pow,encode,Nat.add_mul_div_left _ _ (by decide)]
    exact Nat.zero_add n
  have e := Nat.mod_add_div (encode false n ^^^ 2^46) (2^74)
  rw [Nat.shiftRight_eq_div_pow] at b
  rw [b,show (encode false n ^^^ 2^46)%2^74=Slot.changed.pattern.bits from a] at e
  exact congrArg (build p) e.symm

theorem retrieving {x : Nat} (h : Slot.zero.pattern.has x) (d : Nat) (p : Rail) :
    let c : Cmd := ⟨d,true⟩
    let z := source c.code p x
    let y := Watched.flip z 47
    Record z c false ∧ Record y c true := by
  dsimp only
  refine ⟨record h _ _,?_⟩
  rw [source,toggle]
  exact record (change h) _ p

theorem writing {x : Nat} {s : Slot} (h : s.pattern.has x) (c : Cmd)
    (positive : (s.bit && c.arg)=true) (p : Rail) :
    let z := source c.code p x
    let a := frame z (30*c.increments+224) (12*c.increments+72)
    let y := Watched.flip a 36
    a 36=true ∧ frame y 150 60 36=false ∧
    Stored (frame z c.ticks c.span) false ∧
    ∃ u, Slot.one.pattern.has u ∧ frame y 524 192=build p u := by
  obtain ⟨leg,v,w⟩ := c.read s h
  obtain ⟨k,l⟩ := w positive
  obtain ⟨e,f⟩ := View.written .low l
  obtain ⟨r,t⟩ := c.execute s h
  let a := result c.first x
  let b := Duet.alter a
  let u := result carry b
  have m : frame (source c.code p x) (30*c.increments+224) (12*c.increments+72)=
      source (carry++stroke) p a := by
    rw [c.layout.1,←c.parts.1,←c.parts.2.1,through leg]
  have y : Watched.flip (source (carry++stroke) p a) 36=source (carry++stroke) p b :=
    Duet.altered _ _
  have fwd : frame (source (carry++stroke) p b) 150 60=source stroke p u := by
    have size : width carry=60 ∧ time carry=150 := turns_size 5
    rw [←size.1,←size.2,through k]
  have back : frame (source stroke p u) 374 132=build p (result stroke u) := by
    have size : width stroke=132 ∧ time stroke=374 := by decide +kernel
    rw [←size.1,←size.2,depart e]
  have orig := (c.next s).stored t p
  dsimp only
  rw [m,y]
  refine ⟨?_,?_,?_,result stroke u,f,?_⟩
  · exact (measured v (compile (carry++stroke) p)).2.trans positive
  · rw [fwd]
    exact (View.shown .low l (compile stroke p)).2
  · rw [←c.size.1,←c.size.2,depart r]
    rw [c.next_bit,positive] at orig
    exact orig
  rw [show 524=150+374 by decide,show 192=60+132 by decide,←frames,fwd,back]

end Rule30.Watched.Control.Motion.Vault
