import Rule30.ForwardLoomSieveCode

/-! A complete parse at the chosen time can be spurious even
when both the phase and the entire remaining word agree. -/
namespace Rule30.ForwardLoom.Sieve
open HiddenTile
open Rotor.Front.Pair.Compass.Queue (launch)
open Rotor.Front.Pair.Compass.Queue.Flare
open Rotor.Front.Pair.Compass.Queue.Fast (Clock shape)
open Focus.Path (elapsed state live)

variable {d : Nat} {u v : Bits} {b : Bool}

theorem phaseSlot (d : Nat) : address d/3%24=22 := by
  have e (m : Nat) : work m%24=0 := by
    induction m with
    | zero => rfl
    | succ m ih => rw [work,Nat.pow_succ,Nat.pow_succ 2];omega
  have f := e d
  unfold address index size
  omega

theorem rankAt (h : Fits d u v) :
    (clock d u v true).E+age d u v=launch (address d) payload :=
  arrival h

theorem candidate (h : Fits d u v) :
    let q := clock d u v true
    let y := q.row (age d u v)
    (∀ j w,q.parse y j w=true ↔ j=address d ∧ w=payload) ∧
    q.Mark program.size 22 y ∧ y (q.tap (address d+1))=true := by
  have e := (clock d u v true).parsed (rankAt h)
  exact ⟨e,⟨address d,_,phaseSlot d,(e _ payload).mpr ⟨rfl,rfl⟩⟩,sensed h true⟩

theorem resumed (d : Nat) (u v : Bits) (b : Bool) {j : Nat}
    (a : live program (raw d u v b) j) :
    let q := clock d u v b
    let t := elapsed program (raw d u v b) j
    let z := state program (raw d u v b) j
    q.State z t ∧ q.parse (q.row t) (3*j) z.tape=true := by
  obtain ⟨p,e⟩ := Focus.Path.reaches a
  rw [←entry d u v b] at e
  exact ⟨⟨_,p,e⟩,((clock d u v b).parsed e _ _).mpr ⟨rfl,rfl⟩⟩

theorem moving (d : Nat) (u v : Bits) (b : Bool) {j : Nat}
    (a : live program (raw d u v b) (j+1)) :
    let q := clock d u v b
    let t := elapsed program (raw d u v b) j
    let z := state program (raw d u v b) j
    q.State z t ∧ q.parse (q.row t) (3*j) z.tape=true ∧
      ∃ k,0<k ∧ (∀ r,q.RawMove (shape program) (q.row t) r ↔ r=k) ∧
        t+k=elapsed program (raw d u v b) (j+1) ∧ q.State (CTS.next z) (t+k) :=
  Focus.Path.move (loaded d u v b) (entry d u v b) a

theorem firstMarked (h : Fits d u v) (e : Accept u v b) :
    let q := clock d u v b
    q.RawReport (shape program) 22 (index d) 0 ∧
    (∀ j<index d,¬q.RawReport (shape program) 22 j 0) ∧
    elapsed program (raw d u v b) (index d)=age d u v ∧
    state program (raw d u v b) (index d)=finish ∧
    live program (raw d u v b) (index d) := by
  have g := walk h e
  refine ⟨(reports _ _ _ _ _).mpr ?_,fun j l m => g.2 j l ((reports _ _ _ _ _).mp m),
    (real h e).2,(real h e).1,g.live (by simp [finish,atPhase,payload])⟩
  rw [g.1]
  exact mark

theorem continuing (h : Fits d u v) (z : ¬Accept u v b) :
    (∀ j,¬(clock d u v b).RawReport (shape program) 22 j 0) ∧
    (∀ k,∃ j≥k,writes (state program (raw d u v b) j)) ∧
    (∀ k,live program (raw d u v b) k) := by
  have a := denied h z
  exact ⟨fun j e => (a j).1 ((reports _ _ _ _ _).mp e),a.recurs,fun _ i _ => (a i).2⟩

theorem outside (h : Fits d u v) (z : u.count true≠v.count true) (j : Nat) :
    elapsed program (raw d u v true) j≠age d u v := by
  intro e
  have a : ¬Accept u v true := fun a => z a.2
  have g := (resumed d u v true ((continuing h a).2.2 j)).1
  rw [e] at g
  exact (denied h a j).1 (((clock d u v true).mark (p:=target) g).mpr (candidate h).2.1)

theorem authentic (h : Fits d u v) :
    Elm.alarm (run (physical d u v true)) ↔
      ∃ j,elapsed program (raw d u v true) j=age d u v := by
  rw [answer h,source h]
  constructor
  · intro g
    exact ⟨_,(real h g).2⟩
  rintro ⟨j,l⟩
  exact ⟨rfl,Classical.byContradiction fun e => outside h e j l⟩

end Rule30.ForwardLoom.Sieve
