import Rule30.DoubleRelayBobbinTrackPostTocsinReader

/-! Flip only the live physical bit at any visit. Every later
gate bit and every decoded reply flips. All timing stays fixed. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
open TrackChime
open TrackChime.Courier
open TagRelay TagRelay.Apex
open HiddenTile.Fir (view)
open HiddenTile.Holly.Home.Sixteen (Nibble)
open HiddenTile.Holly.Home.Sixteen renaming Ready → Armed
open Routing.Op (LeftEq)
set_option Elab.async false
set_option maxHeartbeats 450000
set_option maxRecDepth 1800

def rest (p : Plan) (n : Nat) : Plan := fun j => p (n+j)
def change (x : Row) := Quiet.Beam.veto x 0 166

variable {x y : Row} {p : Plan} {b : Bool} {n : Nat}

theorem tailBlock (p : Plan) (n j l : Nat) (x : Row) :
    prefixRow (rest p n) j l x=prefixRow p (n+j) l x := by
  induction l generalizing j with
  | zero => rfl
  | succ l ih =>
    rw [prefixRow,prefixRow,rest,ih,←Nat.add_assoc]

theorem tailTape (p : Plan) (n : Nat) : tape p n=tape (rest p n) 0 := by
  funext i
  rw [tape,tape,tailBlock,Nat.add_zero]

theorem toggle (h : gate x y b) : gate (change x) y (!b) := by
  constructor
  · intro j l
    rw [view,change,Quiet.Beam.veto,if_neg (by omega),run]
    exact h.1 j l
  intro i r
  have z := h.2 i r
  rw [view] at z
  rw [view,change,Quiet.Beam.veto,run,←z]
  have e : ∀v : Bool,∀q : Fin 5,(Courier.word (!v)).testBit q.val=
      if 162+(0+(q.val:Int))=166 then !(Courier.word v).testBit q.val
      else (Courier.word v).testBit q.val := by decide
  exact e b ⟨i,r⟩

theorem only (x : Row) (i : Int) : x i≠change x i ↔ i=166 := by
  rw [change,Quiet.Beam.veto,run]
  split <;> simp_all

theorem complement (p : Plan) (b : Bool) (n : Nat) : state p (!b) n= !(state p b n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state,state,ih,update,update]
    cases (p n).invert <;> cases state p b n <;> rfl

theorem input (p : Plan) (b : Bool) (n : Nat) :
    gate (run (init p b) (time p n)) (tape (rest p n) 0) (state p b n) := by
  rw [←tailTape]
  exact execute (first p b) n

theorem correction (p : Plan) (b : Bool) (n m : Nat) :
    let x := run (init p b) (time p n)
    let q := rest p n
    let a := run x (time q m) 166
    run (change x) (time q m) 166= !a ∧
      Fetch x 0 m (time q (m+1)) a ∧
      Fetch (change x) 0 m (time q (m+1)) (!a) := by
  intro x q a
  have g := input p b n
  have h := toggle g
  have e : a=state q (state p b n) m := site (execute g m)
  have f := (complement q (state p b n) m).trans (congrArg Bool.not e.symm)
  exact ⟨(site (execute h m)).trans f,
    (fetch g (by decide)).mpr ⟨rfl,e⟩,
    (fetch h (by decide)).mpr ⟨rfl,f.symm⟩⟩

end Rule30.DoubleRelay.Bobbin.Track.Post.Tocsin
