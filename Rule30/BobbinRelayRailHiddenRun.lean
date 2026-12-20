import Rule30.BobbinRelayRailHidden

/-!
Unmasking with two additional scans restores the standard S5 interface.
The complete intermediate register, visible inlet and all remaining
stock are identical for every choice of the earlier input or edit.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
open RingScan Carry Shadow.Control
set_option Elab.async false

def stock2 (f : Program) := push (push (stock f 0))

def input (y : Bool) (f : Program) :=
  Rec.concat (register false (Contact.wire true y)) 36
    (Contact.instruction (packed true (stock2 f)))

def store (y v : Bool) (f : Program) := replace (passes (input y f) 3) 41 v
def covered (y v : Bool) (f : Program) := passes (store y v f) 3

theorem start (y : Bool) (f : Program) :
    Contact.Ready (input y f) 36 (Contact.wire true y)
      (Contact.instruction (packed true (stock2 f))) := by
  have h : Holds (input y f) 0 (Contact.wire true y) := by
    refine ⟨false,fun i l => ?_⟩
    rw [Nat.zero_add]
    exact if_pos l
  exact ⟨h.carries,Rec.tail _ _ _⟩

theorem raw (y : Bool) (f : Program) :
    Stack.slice (passes (input y f) 3) 40=(true,y,false) := by
  have h := (Contact.produced (start y f)).1
  refine Eq.trans ?_ (Contact.pair true y false).1
  exact Prod.ext (h 4 (by decide))
    (Prod.ext (h 5 (by decide)) (h 6 (by decide)))

theorem intact (y : Bool) (f : Program) : store y y f=passes (input y f) 3 := by
  have h : passes (input y f) 3 41=y :=
    congrArg (fun a : Bits => a.2.1) (raw y f)
  funext i
  rw [store,replace];split
  · subst i;exact h.symm
  rfl

theorem zero (x : Tape) : drop x 0=x := by funext i;simp [drop]

theorem triple {x z : Tape} {n i : Nat} (h : ∀ j<n,x j=z j) (l : i<n) :
    passes x 3 i=emit idle z i := by
  have e := read x 0
  rw [zero,zero] at e
  rw [e]
  exact compare h _ l

theorem low (y : Bool) (f : Program) (i : Nat) (l : i<72) : input y f i=first y i := by
  rw [header y i l,input,Rec.concat,Rec.concat]
  split
  · rfl
  exact if_pos (by omega : i-36<36)

theorem patch (y v : Bool) (f : Program) (i : Nat) (l : i<72) :
    store y v f i=written y v i := by
  rw [store,←record y v i l,replace,replace,triple (low y f) l]

theorem common (y v : Bool) (f : Program) :
    Contact.Ready (store y v f) 72 1 (packed true (stock2 f)) := by
  constructor
  · have e := stream (store y v f) 0 72
    rw [Nat.zero_add,zero,agree (patch y v f)] at e
    exact e.trans (finite y v).1
  · have e : drop (store y v f) 72=drop (passes (input y f) 3) 72 := by
      funext i
      exact if_neg (by omega : 72+i≠41)
    exact e.trans (Contact.produced (start y f)).2

theorem visible (y v : Bool) (f : Program) :
    (∀ i<36,covered y v f (72+i)=register true 0 i) ∧
    drop (covered y v f) 108=stock2 f := by
  have h := common y v f
  have e (i : Nat) (l : i<36) : drop (store y v f) 72 i=mask true i :=
    (congrFun h.tail i).trans (if_pos l)
  constructor
  · intro i l
    have t := congrFun (read (store y v f) 72) i
    rw [h.active,compare e _ l,output _ _ _ l] at t
    exact t
  · exact (transfer (n:=36) h.active (show Ahead _ _ _ from h.tail)).2

theorem hiddenState (y v : Bool) (f : Program) :
    head (covered y v f) 108=(key 0,key (hidden v)) := by
  have eq (i : Nat) (l : i<108) : covered y v f i=second y v i := by
    by_cases e : i<72
    · exact (triple (patch y v f) e).trans (conceal y v i e)
    obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt e)
    rw [(visible _ _ _).1 _ (by omega),register0 _ _ _ (by omega)]
  exact (compared eq).trans (finite y v).2

theorem same (y v y' v' : Bool) (f : Program) :
    inlet (covered y v f) 108=inlet (covered y' v' f) 108 ∧
    ∀ i≥72,covered y v f i=covered y' v' f i := by
  refine ⟨(congrArg Prod.fst (hiddenState y v f)).trans
    (congrArg Prod.fst (hiddenState y' v' f)).symm,fun i l => ?_⟩
  by_cases t : i<108
  · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le l
    rw [(visible _ _ _).1 _ (by omega),(visible _ _ _).1 _ (by omega)]
  obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt t)
  exact congrFun ((visible y v f).2.trans (visible y' v' f).2.symm) r

theorem restored (y v : Bool) (f : Program) :
    Contact.Ready (passes (covered y v f) 2) 108 (hidden v) (stock f 0) := by
  have h := hiddenState y v f
  have a := congrArg (fun q : Five => q.1.1) h
  have b := congrArg (fun q : Five => q.1.2.1) h
  have c := congrArg Prod.snd h
  simp only [head,inlet,key] at a b
  simp only [head] at c
  refine ⟨c,?_⟩
  rw [passes,passes,passes,handover,handover,a,b,(visible _ _ _).2,stock2,
    Shadow.Control.initial,Shadow.Control.initial,recover,recover]

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
