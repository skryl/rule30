import Rule30.CompassQueueFlareRunwayLive

/-! The steering exterior supports the same P=2 raw clock.
Input coordinates depend only on the leading bit. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
open Fast (Clock)
open Watched.Control.Motion.Vault.Ray (walk)
open CTS (Program)
open Ruler (frame)

def program : Program where
  size := 2
  positive := by decide
  rules i := if i.val=0 then [true,false] else []

def target : Plan.Target where
  prog := program
  mark := ⟨1,by decide⟩
  width := 2
  expands := by decide
  fits := by
    intro i
    change (if i.val=0 then [true,false] else []).length≤2
    split <;> decide

variable (s : Tape)

theorem returns : walk (bits s) 2>>>35=bits s>>>35 := by
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

def clock : Clock where
  x := start s
  d := 77
  P := 2
  E := launch 0 (tape s)
  H := (upper s).returns (k:=35) (returns s)
  B j := (77-Anchor.inspect (2^(1+j))).toNat
  L j := by
    have h := Anchor.deep (2^(1+j))
    have b : 0≤(↑(2^(1+j):Nat):Int) := Int.ofNat_nonneg _
    rw [show 2*2^j=2^(1+j) by rw [Nat.pow_add],
      show 77-↑(77-Anchor.inspect (2^(1+j))).toNat=Anchor.inspect (2^(1+j)) by omega]
    exact Anchor.changed (prepared _) _

theorem loaded : (clock s).Loaded program := by
  have h : (List.ofFn fun i : Fin (Fast.raw program).length =>
      (walk (bits s) 1).testBit (36+i.val))=Fast.raw program := by
    cases s with
    | empty => decide
    | single a => cases a <;> decide
    | pair a b => cases a <;> cases b <;> decide
  apply Eq.trans _ h
  unfold Clock.table
  congr 1
  funext i
  rw [←(upper s).run 1 (36+i.val)]
  change frame (start s) 1 (77+1+↑i.val)=_
  exact congrArg (frame (start s) 1)
    (show (77:Int)+1+↑i.val=42+↑(36+i.val:Nat) by omega)

theorem report (i : Nat) : (clock s).RawReport [2,0] 1 i 0 ↔
    target.marked (Focus.Path.state program (tape s) i) :=
  ((clock s).rawMarkedStep (p:=target) (loaded s) ((clock s).start (w:=tape s) rfl) i).symm

theorem firstTap : (clock s).tap 1=74 := by
  apply (clock s).locate ((upper s).higher 32) 1
  rw [show (clock s).P=2 from rfl]
  cases s with
  | empty => decide
  | single a => cases a <;> decide
  | pair a b => cases a <;> cases b <;> decide

variable (a b : Bool)

theorem pairTap : (clock (.pair a b)).tap 4=42+↑(second a) :=
  (clock (.pair a b)).locate ((upper _).higher (second a)) 4 (by
    rw [show (clock (.pair a b)).P=2 from rfl];cases a <;> cases b <;> decide +kernel)

theorem literal :
    start (.single a) ((clock (.single a)).tap 1)=a ∧
    start (.pair a b) ((clock (.pair a b)).tap 1)=a ∧
    start (.pair a b) ((clock (.pair a b)).tap 4)=b := by
  rw [firstTap,firstTap,pairTap]
  cases a <;> cases b <;> decide

theorem toggle :
    Copy.flip (start (.pair a false)) (42+↑(second a))=start (.pair a true) := by
  rw [start,switch,start]
  have h : (bits (.pair a false) ^^^ 2^(second a))=bits (.pair a true) := by
    cases a <;> decide
  rw [h]

theorem singleton : Copy.flip (start (.single true)) 74=start (.single false) :=
  switch (bits (.single true)) 32

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Retry.Anchor.Runway.Live
