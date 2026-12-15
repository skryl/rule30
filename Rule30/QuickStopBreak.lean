import Rule30.QuickStopGap
import Rule30.QuickStopAlarm

/-! The oscillator is one physical site. Its first omitted high
is also the first completion of a four-tick word. No assumption
about the later input beyond pulse spacing is needed for the
permanent loss of period eleven. -/
namespace Rule30.Quick.Stop

def idle (t : Nat) := (0x1f5:Nat).testBit (t%11)

def cyclic (x : Row) := ∀ t,run x t 3=run x (t+11) 3

def recovers (x : Row) := ∃ n,∀ t,n≤t → run x t 3=run x (t+11) 3

def loss (x : Row) (t : Nat) :=
  11≤t ∧ run x (t-11) 3=true ∧ run x t 3=false

def mark (x : Row) (t : Nat) :=
  3≤t ∧ run x (t-3) 3=false ∧ run x (t-2) 3=true ∧
    run x (t-1) 3=true ∧ run x t 3=false

theorem minimal (d : Nat) (l : 0<d) (a : d<11) : ∃ i,i<11 ∧ idle i≠idle (i+d) := by
  have e : ∀ j : Fin 11,0<j.val → ¬∀ i : Fin 11,idle i.val=idle (i.val+j.val) := by
    unfold idle
    decide +kernel
  apply Classical.byContradiction
  intro h
  exact e ⟨d,a⟩ l (fun i => Classical.byContradiction (fun v => h ⟨_,i.isLt,v⟩))

theorem period (t : Nat) : idle (t+11)=idle t := by
  unfold idle
  rw [show (t+11)%11=t%11 by omega]

private theorem absent (t : Nat) :
    ¬(idle t=false ∧ idle (t+1)=true ∧ idle (t+2)=true ∧ idle (t+3)=false) := by
  have e : ∀ j : Fin 11,
      ¬(idle j.val=false ∧ idle (j.val+1)=true ∧ idle (j.val+2)=true ∧ idle (j.val+3)=false) := by
    unfold idle
    decide +kernel
  have v := e ⟨t%11,by omega⟩
  simp only [idle,Nat.mod_mod,show (t%11+1)%11=(t+1)%11 by omega,
    show (t%11+2)%11=(t+2)%11 by omega,show (t%11+3)%11=(t+3)%11 by omega] at v
  exact v

variable {p : Stream} {x : Row} {k t : Nat}

theorem Installed.quiet (h : Installed p x) (a : ∀ j,j≤t/11 → p j=false) :
    run x t 3=idle t := by
  have m : memory p (t/11)=false := by
    apply Bool.eq_false_iff.mpr
    intro y
    obtain ⟨j,u,v⟩ := (stored _ _).mp y
    exact Bool.false_ne_true ((a _ (by omega)).symm.trans v)
  have v := h.read (t/11) (t%11) 2 (by omega) (by decide) (Or.inl m)
  rw [m,a _ (by omega),show 11*(t/11)+t%11=t by omega] at v
  exact v

theorem Installed.through (h : Installed p x) (f : First p k) (l : t<11*k+6) :
    run x t 3=idle t := by
  by_cases e : t<11*k
  · exact h.quiet fun j a => f.2 _ (by omega)
  have m := f.empty (j:=k) (by omega)
  have v := h.read k (t%11) 2 (by omega) (by decide) (Or.inl m)
  rw [m,f.1,show 11*k+t%11=t by omega] at v
  have y : ∀ i : Fin 6,(trace false true 2).testBit i.val=(0x1f5:Nat).testBit i.val := by
    decide +kernel
  exact v.trans (y ⟨_,by omega⟩)

theorem Installed.miss (h : Installed p x) (f : First p k) :
    idle (11*k+6)=true ∧ run x (11*k+6) 3=false := by
  constructor
  · unfold idle
    rw [show (11*k+6)%11=6 by omega]
    decide
  rw [h.decision,f.1,f.empty (by omega)]
  rfl

theorem Installed.detect (h : Installed p x) (f : First p k) (e : 0<k) :
    loss x (11*k+6) ∧ ∀ t<11*k+6,11≤t → run x t 3=run x (t-11) 3 := by
  refine ⟨⟨by omega,?_,(h.miss f).2⟩,?_⟩
  · rw [h.through f (by omega),←period,Nat.sub_add_cancel (by omega)]
    exact (h.miss f).1
  intro t l u
  rw [h.through f l,h.through f (by omega),←period (t-11),Nat.sub_add_cancel u]

theorem Installed.word (h : Installed p x) (f : First p k) :
    mark x (11*k+6) ∧ ∀ t<11*k+6,¬mark x t := by
  constructor
  · refine ⟨by omega,?_,?_,?_,(h.miss f).2⟩
    all_goals rw [h.through f (by omega)]
    · unfold idle
      rw [show (11*k+6-3)%11=3 by omega]
      decide
    · unfold idle
      rw [show (11*k+6-2)%11=4 by omega]
      decide
    · unfold idle
      rw [show (11*k+6-1)%11=5 by omega]
      decide
  rintro t u ⟨e,a,b,c,d⟩
  apply absent (t-3)
  rw [show t-3+1=t-2 by omega,show t-3+2=t-1 by omega,show t-3+3=t by omega]
  exact ⟨(h.through f (by omega)).symm.trans a,(h.through f (by omega)).symm.trans b,
    (h.through f (by omega)).symm.trans c,(h.through f u).symm.trans d⟩

theorem earliest (q : ∃ k,p k=true) : ∃ k,First p k := by
  obtain ⟨k,e⟩ := q
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases a : ∃ j,j<k ∧ p j=true
    · obtain ⟨j,l,v⟩ := a
      exact ih j l v
    exact ⟨k,e,fun j l => Bool.eq_false_iff.mpr (fun v => a ⟨_,l,v⟩)⟩

theorem Installed.exact_stop (h : Installed p x) (sp : Spaced p) :
    (¬recovers x ↔ alarm.eventually x) ∧ (¬cyclic x ↔ alarm.eventually x) ∧
    ((∃ t,mark x t) ↔ alarm.eventually x) := by
  by_cases a : alarm.eventually x
  · obtain ⟨j,f⟩ := earliest (h.event.mp a)
    have b : ¬recovers x := by
      rintro ⟨n,q⟩
      obtain ⟨i,_,y⟩ := h.irreversible sp f.1 (t:=n+11*j+6) (by omega)
      exact y (q _ (by omega))
    exact ⟨iff_of_true b a,iff_of_true (fun g => b ⟨0,fun t _ => g t⟩) a,
      iff_of_true ⟨_,(h.word f).1⟩ a⟩
  have off (j : Nat) : p j=false := Bool.eq_false_iff.mpr (fun v => a (h.event.mpr ⟨j,v⟩))
  have steady (i : Nat) := h.quiet (t:=i) (fun j _ => off j)
  have c : cyclic x := by intro t;rw [steady,steady,period]
  have g : ¬∃ t,mark x t := by
    rintro ⟨t,l,e,f,v,w⟩
    apply absent (t-3)
    rw [show t-3+1=t-2 by omega,show t-3+2=t-1 by omega,show t-3+3=t by omega,
      ←steady,←steady,←steady,←steady]
    exact ⟨e,f,v,w⟩
  exact ⟨iff_of_false (not_not_intro ⟨0,fun i _ => c i⟩) a,
    iff_of_false (not_not_intro c) a,iff_of_false g a⟩

end Rule30.Quick.Stop
