import Rule30.LampStopStationRun

/-!
The gate result determines a specific future clock sample 29 ticks
later. The affirmative case yields the unique break, checked even for
windows across the comparison. A negative result rearms the gate.
-/
namespace Rule30.LampStop.Station
open Quick Quick.Stop Quick.Stop.Free Quick.Stop.Free.Port
open Quick.Stop.Free.Port.Map.Ten (Break marker)
set_option Elab.async false
set_option maxHeartbeats 1200000

abbrev Recording := Nat → Row

structure Joined (x : Row) (k : Nat) (f : Recording) (y : Row) : Prop where
  out : Output (run x (11*k)) y
  before : ∀ t<11*k+3, ∀ i≤4, f t i=run x t i
  after : ∀ t, 11*k+3≤t → f t=run y (t-(11*k+3))

variable {x y u : Row} {k t : Nat} {f : Recording}

def due (k : Nat) := 11*k+32
def next (k : Nat) := 11*(k+1)

theorem Joined.past (g : Joined x k f y) (l : t<next k) (i : Int) (hi : i≤4) :
    f t i=run x t i := by
  unfold next at l
  by_cases b : t<11*k+3
  · exact g.before _ b i hi
  have same : run y (t-(11*k+3)) i=run (run (run x (11*k)) 3) (t-(11*k+3)) i :=
    light_cone (fun z _ _ => g.out.west _ (by omega))
  rw [g.after t (by omega),same,←run_add,←run_add,show 11*k+(3+(t-(11*k+3)))=t by omega]

theorem Joined.future (g : Joined x k f y) (l : next k≤t) :
    f t=run (run y 8) (t-next k) := by
  unfold next at l ⊢
  rw [g.after t (by omega),←run_add,show t-(11*k+3)=8+(t-11*(k+1)) by omega]

private theorem quiet (h : Primed x) (e : eligible x k) (g : Joined x k f y) (l : t<next k) :
    f t 3=idle t ∧ ¬ Port.Queue.alarm.fires (f t) := by
  have s := g.past l
  have early : run x t 3=idle t ∧ ¬Port.Queue.alarm.fires (run x t) := by
    by_cases b : t<11*k
    · exact (Port.Queue.protected_until h e _ b).2
    have a := h.visit e
    have small : t-11*k<11 := by unfold next at l;omega
    have m := a.armed.through (k:=1) (t:=t-11*k)
      (fun j z => by rw [show j=0 by omega];exact a.wait) (by omega)
    have p := a.armed.timing .now (t:=t-11*k) (by rw [a.wait];exact small)
    rw [←run_add,Nat.add_sub_of_le (by omega : 11*k≤t)] at p m
    rw [idle,show (t-11*k)%11=t%11 by omega] at m
    exact ⟨m,fun bad => Bool.false_ne_true (a.wait.symm.trans (p.mp bad).1)⟩
  refine ⟨(s _ (by decide)).trans early.1,?_⟩
  intro alarm
  apply early.2
  intro i
  have hi : i.val<5 := by simpa [Port.Queue.alarm,Signal.alarm] using i.isLt
  rw [←s _ (by simp only [Port.Queue.alarm,Signal.alarm];omega)]
  exact alarm i

private theorem clear (v : ∀ i≤t,f i 3=idle i) : ¬marker f t := by
  rintro ⟨l,u,r,w,b,d⟩
  have a : ∀ i : Fin 11,
      ¬(idle i.val=true ∧ idle (i.val+1)=true ∧ idle (i.val+2)=true ∧
        idle (i.val+3)=false ∧ idle (i.val+4)=true) := by
    unfold idle
    decide +kernel
  have h := a ⟨(t-4)%11,by omega⟩
  rw [v _ (by omega)] at u r w b d
  unfold idle at *
  simp only [Nat.mod_mod,show ((t-4)%11+1)%11=(t-3)%11 by omega,
    show ((t-4)%11+2)%11=(t-2)%11 by omega,show ((t-4)%11+3)%11=(t-1)%11 by omega,
    show ((t-4)%11+4)%11=t%11 by omega] at h
  exact h ⟨u,r,w,b,d⟩

theorem stop (h : Primed x) (e : eligible x k) (g : Joined x k f y) (b : y 22=false) :
    Break f (due k) := by
  have a := armed (h.visit e) g.out
  have m := release (h.visit e) g.out b
  have same (v : Nat) (l : v<due k) : f v 3=idle v := by
    by_cases q : v<next k
    · exact (quiet h e g q).1
    rw [g.future (by omega),(a.loss m).2.2 _ (by unfold due at l;unfold next at q ⊢;omega),
      idle,idle,show (v-next k)%11=v%11 by unfold next at q ⊢;omega]
  have d : due k=next k+21 := by unfold due next;omega
  refine ⟨same,?_,?_,?_⟩
  · intro v
    by_cases q : v<next k+4
    · exact iff_of_false (clear (fun i l => same i (by omega))) (by omega)
    have w := a.word (t:=v-next k) m
    unfold reports at w
    rw [marker,g.future (show next k≤v-4 by omega),g.future (show next k≤v-3 by omega),
      g.future (show next k≤v-2 by omega),g.future (show next k≤v-1 by omega),g.future (by omega),
      show v-4-next k=v-next k-4 by omega,show v-3-next k=v-next k-3 by omega,
      show v-2-next k=v-next k-2 by omega,show v-1-next k=v-next k-1 by omega,
      show (4≤v)=(4≤v-next k) by apply propext;omega,w]
    omega
  · intro v
    by_cases q : v<next k
    · exact iff_of_false (quiet h e g q).2 (by omega)
    rw [g.future (by omega),Port.Queue.alarm,a.spot]
    change (∃ j, First (trial (run y 8)) j ∧ v-next k=11*j+10) ↔ _
    rw [←a.exact_word,a.word m]
    omega
  intro v l
  obtain ⟨j,r,p⟩ := a.irreversible m (t:=v-next k) (by omega)
  refine ⟨j,r,?_⟩
  rw [g.future (by omega),g.future (by omega),show v+j-next k=v-next k+j by omega,
    show v+j+11-next k=v-next k+j+11 by omega]
  exact p

theorem resetClock (h : Primed x) (e : eligible x k) (g : Joined x k f y) (b : y 22=true) :
    Primed (f (next k)) ∧ ∀ v<due k+11, f v 3=idle v := by
  have a := reset (h.visit e) g.out b
  refine ⟨?_,?_⟩
  · rw [g.future (Nat.le_refl _),Nat.sub_self,run]
    exact a
  intro v l
  by_cases q : v<next k
  · exact (quiet h e g q).1
  have short : v-next k<32 := by unfold due at l;unfold next;omega
  have m : run (run y 8) (v-next k) 3=idle (v-next k) := by
    cases eq : Map.Ten.quick (run y 8) with
    | false => exact Map.Ten.wait a eq _ (by omega)
    | true => exact (Map.Ten.fastOrdinary a eq).1 _ short
  rw [g.future (by omega),m,idle,idle,show (v-next k)%11=v%11 by unfold next at q ⊢;omega]

theorem response (h : Primed x) (e : eligible x k) (g : Joined x k f y) :
    f (due k) 3=(!y 22) ∧
    (y 22=false → Break f (due k)) ∧
    (y 22=true → Primed (f (next k)) ∧ ∀ v<due k+11,f v 3=idle v) := by
  refine ⟨?_,stop h e g,resetClock h e g⟩
  cases b : y 22 with
  | false => exact (((stop h e g b).2.1 _).mpr rfl).2.2.2.2.2
  | true =>
    rw [(resetClock h e g b).2 _ (by omega),idle,show due k%11=10 by unfold due;omega]
    decide

end Rule30.LampStop.Station
