import Rule30.BobbinRelayRailHiddenRead

/-!
One unedited orbit and a one-site diagnostic copy. At the intermediate
return every tested ray from the register onward agrees. At the next
return the common fresh operand is present. The following register
exposes the recovered bit through three simultaneous physical gates.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
open RingScan
set_option Elab.async false

def source (y : Bool) (f : Program) := row (input y f)
def initial := date 144 3
def concealed := date 145 6
def receive := date 146 8
def outputAt := date 147 11
def trial (y v : Bool) (f : Program) := Rec.trial (source y f) initial (↑initial-41) v
def sample (x : Row) (t i : Nat) := run x t (↑t-↑i)
def changed (y v : Bool) (f : Program) (t i : Nat) :=
  run (trial y v f) (t-initial) (↑t-↑i)

theorem dates : initial+1<concealed ∧ concealed<receive ∧ receive<outputAt := by
  decide +kernel

theorem generated (y : Bool) (f : Program) :
    Stack.cells (source y f) initial initial 40=(true,y,false) := by
  have e (i : Nat) (l : i<144) :
      run (source y f) initial (↑initial-↑i)=passes (input y f) 3 i := by
    simpa only [source,initial,atTime,Cascade.frame,Int.zero_add] using
      observe (input y f) 144 3 i (by decide) l
  rw [Stack.cells,e _ (by decide),e _ (by decide),e _ (by decide)]
  exact raw y f

theorem constant (y : Bool) (f : Program) :
    run (source y f) (initial+1) (↑initial-41)=true := by
  have e := Stack.consumes (source y f) initial initial 40
  rw [generated] at e
  simpa [Stack.result,Stack.gate] using e

theorem only (y v : Bool) (f : Program) (i : Int) :
    trial y v f i≠run (source y f) initial i ↔ i=↑initial-41 ∧ y≠v := by
  have e : run (source y f) initial (↑initial-41)=y :=
    by simpa [Stack.cells] using congrArg (fun q : Bits => q.2.1) (generated y f)
  by_cases h : i=↑initial-41
  · subst i;simp [trial,Rec.trial,e,ne_comm]
  simp [trial,Rec.trial,h]

theorem stillHigh (y v : Bool) (f : Program) :
    run (trial y v f) 1 (↑initial-41)=true := by
  have h : run (source y f) initial (↑initial-40)=true :=
    by simpa [Stack.cells] using congrArg Prod.fst (generated y f)
  have e : run (source y f) initial (↑initial-42)=false :=
    by simpa [Stack.cells] using congrArg (fun q : Bits => q.2.2) (generated y f)
  rw [run,run,Rule30.step,localRule,show (↑initial-41 : Int)-1=↑initial-42 by omega,
    show (↑initial-41 : Int)+1=↑initial-40 by omega]
  simp [trial,Rec.trial,h,e]

theorem timing (y v : Bool) (f : Program) (d m i : Nat)
    (dpos : 144<d) (room : 3+m≤144) (l : i<144) :
    changed y v f (date d (3+m)) i=passes (store y v f) m i := by
  have e (r : Nat) (hr : r<144) :
      Rec.edited (input y f) 41 initial v r=store y v f r := by
    rw [Rec.edited,store,replace,replace,initial,observe _ _ _ _ (by decide) hr]
  have a := Rec.elapsed (Rec.edited (input y f) 41 initial v) 144 d 3 m i room dpos l
  exact (Rec.placed _ _ _ _ _ _ (Nat.le_of_lt a.1)).symm.trans
    (a.2.trans (Rec.equalPasses e _ _ l))

theorem identical (y v y' v' : Bool) (f : Program) (i : Nat) (l : 72≤i) (r : i<144) :
    changed y v f concealed i=changed y' v' f concealed i := by
  exact (timing y v f 145 3 i (by decide) (by decide) r).trans
    (((same y v y' v' f).2 i l).trans
      (timing y' v' f 145 3 i (by decide) (by decide) r).symm)

theorem operandAt (y v : Bool) (f : Program) : changed y v f receive 110=f 0 := by
  have e := timing y v f 146 5 110 (by decide) (by decide) (by decide)
  rw [show 5=3+2 by decide,passes_add] at e
  exact e.trans (operand _ _ _)

theorem read (y v : Bool) (f : Program) (i : Nat) (l : i<36) :
    changed y v f outputAt (108+i)=answer v (f 0) i := by
  have e := timing y v f 147 8 (108+i) (by decide) (by decide) (by omega)
  rw [show 8=3+2+3 by decide,passes_add _ (3+2) 3,passes_add _ 3 2] at e
  exact e.trans (fresh _ _ _ _ l)

theorem gates (y v : Bool) (f : Program) :
    changed y v f outputAt 118=(v && f 0) ∧
    changed y v f outputAt 110=(v ^^ f 0) ∧
    changed y v f outputAt 113=(!(v || f 0)) :=
  ⟨(read y v f 10 (by decide)).trans (answers _ _).1,
   (read y v f 2 (by decide)).trans (answers _ _).2.1,
   (read y v f 5 (by decide)).trans (answers _ _).2.2⟩

theorem noChange (y : Bool) (f : Program) (t i : Nat) (l : initial≤t) :
    changed y y f t i=sample (source y f) t i := by
  have e : trial y y f=run (source y f) initial := by
    funext j
    exact Decidable.byContradiction (fun h => (only _ _ _ _ |>.mp h).2 rfl)
  rw [changed,e,←run_add,Nat.add_sub_of_le l];rfl

theorem unedited (y : Bool) (f : Program) :
    sample (source y f) receive 110=f 0 ∧
    sample (source y f) outputAt 118=(y && f 0) ∧
    sample (source y f) outputAt 110=(y ^^ f 0) ∧
    sample (source y f) outputAt 113=(!(y || f 0)) := by
  have h := dates
  rw [←noChange _ _ _ _ (by omega),←noChange _ _ _ _ (by omega),
    ←noChange _ _ _ _ (by omega),←noChange _ _ _ _ (by omega)]
  exact ⟨operandAt _ _ _,gates _ _ _⟩

theorem ordinarySame (f : Program) (i : Nat) (l : 72≤i) (r : i<144) :
    sample (source false f) concealed i=sample (source true f) concealed i := by
  have h := dates
  rw [←noChange _ _ _ _ (by omega),←noChange _ _ _ _ (by omega)]
  exact identical _ _ _ _ _ _ l r

end Rule30.ForwardLoom.Bobbin.Relay.Rail.Hidden
