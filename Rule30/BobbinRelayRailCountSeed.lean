import Rule30.BobbinRelayRailCountStock

/-!
Counter startup in one ordinary tick. At time zero a single operand at
site -4 varies. Site -5 starts low. Its tick-one value selects count
zero or count one. In a diagnostic copy that one generated bit can be
replaced. No other cells or times change in the initialization.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
open RingScan Carry Shadow.Control
set_option Elab.async false

def header (y : Bool) : Tape := (if y then 0xea1511 else 0xea1501 : Nat).testBit
def initial (y : Bool) := Rec.concat (header y) 27 early
def changed (y v : Bool) := replace (push (initial y)) 6 v
def source (y : Bool) := row (initial y)
def trial (y v : Bool) := Rec.trial (source y) 1 (-5) v
def count (v : Bool) := (!v).toNat

theorem periodic (y : Bool) : Repeats (initial y) 27 14 :=
  joinRepeats (repeating 0x3d3) (header y) 27

theorem literal (i : Nat) : initial false i≠initial true i ↔ i=4 := by
  by_cases h : i<27
  · have e (j : Fin 27) : header false j.val≠header true j.val ↔ j.val=4 := by
      decide +revert +kernel
    rw [initial,initial,Rec.concat,Rec.concat,if_pos h,if_pos h];exact e ⟨i,h⟩
  simp [initial,Rec.concat,h,show i≠4 by omega]

theorem input (i : Int) : source false i≠source true i ↔ i= -4 := by
  by_cases h : i>0
  · simp [source,row,h,show i≠ -4 by omega]
  rw [source,source,row,row,if_neg h,if_neg h,literal];omega

theorem write (y : Bool) :
    source y (-4)=y ∧ source y (-5)=false ∧ run (source y) 1 (-5)=y := by
  have h := congrFun (run_eq (initial y) 1) 6
  have e : initial y 4=y ∧ initial y 5=false ∧ push (initial y) 6=y := by
    cases y <;> exact ⟨rfl,rfl,rfl⟩
  exact ⟨e.1,e.2.1,h.trans e.2.2⟩

theorem only (y v : Bool) (i : Int) :
    trial y v i≠run (source y) 1 i ↔ i= -5 ∧ v≠y := by
  by_cases h : i= -5
  · subst i;simp [trial,Rec.trial,(write y).2.2]
  simp [trial,Rec.trial,h]

theorem unedited (y : Bool) : trial y y=run (source y) 1 := by
  funext i;exact Decidable.byContradiction (fun h => (only _ _ _ |>.mp h).2 rfl)

theorem fresh (y v : Bool) : drop (changed y v) 27=stock := by
  have a : initial y 25=false := by cases y <;> rfl
  have b : initial y 26=false := by cases y <;> rfl
  have e : drop (changed y v) 27=drop (push (initial y)) 27 := by
    funext i;exact if_neg (by omega : 27+i≠6)
  rw [e,show 27=25+2 by decide,clean _ _ a b,initial,Rec.tail,first]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem boot (y v : Bool) : Ready (changed y v) 27 (count v) stock := by
  have h (i : Nat) (l : i<27) :
      changed y v i=replace (push (header y)) 6 v i := by
    have a : push (initial y) i=push (header y) i :=
      through (n:=27) (fun _ l => if_pos l) 1 i l
    rw [changed,replace,replace,a]
  have e (y v : Bool) :
      walk (List.replicate (length (count v)) cold) (replace (push (header y)) 6 v) 27=
        mark (count v) := by
    decide +revert +kernel
  exact ⟨(launch h _).trans (e y v),fresh _ _⟩

theorem observeAt (y v : Bool) (d k i : Nat) (h : k≤d) (l : i<d) :
    run (trial y v) (date d k) (↑(1+date d k : Nat)-↑i)=passes (changed y v) k i := by
  have e := Rec.placed (initial y) 6 1 v (1+date d k) i (by omega)
  rw [Nat.add_sub_cancel_left,Rec.edited,run_eq (initial y) 1] at e
  exact e.symm.trans (observe _ _ _ _ h l)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter
