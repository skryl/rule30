import Rule30.BobbinRelayRailCountCausal

/-!
A destructive zero test dispatches into the ordinary five-state
controller. The generated physical positivity bit governs the
controller even under a single diagnostic edit at that bit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
open RingScan Carry Shadow.Control
set_option Elab.async false

def plate : Tape := (0x552d : Nat).testBit
def gate (p : Bool) : Tape := (if p then 0x2c72 else 0x2c69 : Nat).testBit
def firstFive : Trace := [cold,hot,warm,hot,cold]
def code (p : Bool) : Signal := (hot,cold,if p then cold else hot)
def endCode : Signal := (warm,hot,warm)
def label (p : Bool) : State := if p then 2 else 3

def input (s : Tape) := fillTrace firstFive (Rec.concat plate 15 (load endCode s))

theorem table (p : Bool) :
    sweep (code p) plate 15=endCode ∧ gate p 4=p ∧
    ∀ i : Fin 15,emit (code p) plate i.val=gate p i.val := by decide +revert +kernel

private theorem digits (q : Carry) : ∃ i,trit i=q := by
  cases q
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

set_option maxHeartbeats 3000000 in
theorem transfer (q : Signal) (p v : Bool) :
    sweep q (replace (gate p) 4 v) 15=key (label v) := by
  have e (i j k : Fin 3) (p v : Bool) :
      sweep (trit i,trit j,trit k) (replace (gate p) 4 v) 15=key (label v) := by
    decide +revert +kernel
  rcases q with ⟨a,b,c⟩
  obtain ⟨i,rfl⟩ := digits a
  obtain ⟨j,rfl⟩ := digits b
  obtain ⟨k,rfl⟩ := digits c
  exact e i j k p v

variable {x s : Tape} {n k : Nat}

theorem enter (h : Ready x n k (input s)) :
    inlet (passes x 5) n=code (positive k) ∧
    drop (passes x 5) n=Rec.concat plate 15 (load endCode s) := by
  have a := firstEight h.profile
  rw [show 8=5+3 by decide,join,triple,
    show start8 (positive k)=firstFive++trits (code (positive k)) from rfl] at a
  obtain ⟨e,r⟩ := List.append_inj a (Counter.size _ _ 5)
  exact ⟨injective r,restore firstFive e h.tail⟩

theorem written (h : Ready x n k (input s)) :
    Window (passes x 8) n 15 (gate (positive k)) ∧ drop (passes x 8) (n+15)=s := by
  obtain ⟨a,e⟩ := enter h
  have eq (i : Nat) (l : i<15) : drop (passes x 5) n i=plate i :=
    (congrFun e i).trans (if_pos l)
  rw [show 8=5+3 by decide,passes_add]
  constructor
  · intro i hi
    have r := congrFun (read (passes x 5) n) i
    rw [a,compare eq _ hi] at r
    exact r.trans ((table _).2.2 ⟨i,hi⟩)
  apply unload (q:=endCode)
  · rw [stream,Rail.agree eq,a,(table _).1]
  rw [Rec.split,e,Rec.tail]

theorem contact (h : Ready x n k (input s)) :
    passes x 8 (n+4)=positive k :=
  ((written h).1 _ (by decide)).trans (table _).2.1

theorem forced (h : Ready x n k (input s)) (v : Bool) :
    Contact.Ready (replace (passes x 8) (n+4) v) (n+15) (label v) s := by
  obtain ⟨a,r⟩ := written h
  have e (i : Nat) (hi : i<15) :
      drop (replace (passes x 8) (n+4) v) n i=replace (gate (positive k)) 4 v i := by
    rw [drop,replace,replace,a i hi];simp
  constructor
  · rw [stream,Rail.agree e,transfer]
  funext i
  rw [drop,replace,if_neg (by omega)]
  exact congrFun r i

theorem ordinary (h : Ready x n k (input s)) :
    Contact.Ready (passes x 8) (n+15) (label (positive k)) s := by
  have e : replace (passes x 8) (n+4) (positive k)=passes x 8 := by
    funext i;rw [replace];split
    · subst i;exact (contact h).symm
    rfl
  exact e ▸ forced h (positive k)

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Profile.Counter.Dispatch
