import Rule30.QuickStopFreeTraceCue
import Rule30.QuickStopFreeTraceCount

/-! Every block of eleven samples at site one tells whether
the break at site three happened strictly before that block.
No initial phase and no earlier samples are needed. -/
namespace Rule30.Quick.Stop.Free.Trace

def dark (x : Row) (t : Nat) := ∀ r<4,run x (t+r) 1=false
def status (x : Row) (t : Nat) := ∃ u,u<8 ∧ dark x (t+u)

variable {x : Row} {t k : Nat}

private theorem early (a : Armed x) (e : ∀ j<k,trial x j=false) (l : t+3<11*k) :
    ¬dark x t := by
  have g : ∀ s : Fin 11, ¬∀ r : Fin 4,(waiting (s.val+r.val)).2.1=false := by
    decide +kernel
  intro h
  apply g ⟨t%11,by omega⟩
  intro r
  have v := h r.val r.isLt
  have y : run x (t+r.val) 1=(waiting (t+r.val)).2.1 :=
    congrArg (fun z => z.2.1) (initial a e (by omega))
  rw [y,waiting] at v
  dsimp only [waiting]
  rw [show (t%11+r.val)%11=(t+r.val)%11 by omega]
  exact v

private theorem final_test (a : Armed x) (e : First (trial x) k) (l : 11*k+16≤t) :
    dark x t ↔ 7≤t%11 := by
  have v (r : Nat) : run x (t+r) 1=(0x78:Nat).testBit ((t+r)%11) :=
    congrArg (fun z => z.2.1) (final a e (t:=t+r) (by omega))
  have g : ∀ s : Fin 11, (∀ r : Fin 4,(0x78:Nat).testBit ((s.val+r.val)%11)=false) ↔
      7≤s.val := by decide +kernel
  have h := g ⟨t%11,by omega⟩
  dsimp only at h
  rw [←h]
  constructor
  · intro m r
    rw [show (t%11+r.val)%11=(t+r.val)%11 by omega,←v]
    exact m _ r.isLt
  intro m r u
  rw [v,show (t+r)%11=(t%11+r)%11 by omega]
  exact m ⟨r,u⟩

private theorem prior (a : Armed x) (e : First (trial x) k) (l : t<11*k+16) :
    ¬dark x t := by
  by_cases b : t<11*k
  · have g : ∀ s : Fin 11, ¬∀ r : Fin 4,(waiting (s.val+r.val)).2.1=false := by
      decide +kernel
    have q (u : Nat) (m : u<11*k+3) : trio (run x u)=waiting u := by
      by_cases w : u<11*k
      · exact initial a e.2 w
      rw [trace a e,if_neg w,if_pos (by omega)]
      have d : ∀ s : Fin 3,transition s.val=waiting s.val := by decide +kernel
      have f := d ⟨u-11*k,by omega⟩
      simpa only [waiting,beat,show (u-11*k)%11=u%11 by omega] using f
    intro w
    apply g ⟨t%11,by omega⟩
    intro r
    have u : run x (t+r.val) 1=(waiting (t+r.val)).2.1 :=
      congrArg (fun z => z.2.1) (q _ (by omega))
    have v := w _ r.isLt
    rw [u,waiting] at v
    dsimp only [waiting]
    rw [show (t%11+r.val)%11=(t+r.val)%11 by omega]
    exact v
  intro w
  have g : ∀ s : Fin 16, ¬∀ r : Fin 4,(transition (s.val+r.val)).2.1=false := by
    decide +kernel
  apply g ⟨t-11*k,by omega⟩
  intro r
  have u := middle a e (t:=t-11*k+r.val) (by omega)
  rw [show 11*k+(t-11*k+r.val)=t+r.val by omega] at u
  exact (congrArg (fun z => z.2.1) u).symm.trans (w _ r.isLt)

theorem darkness (a : Armed x) (e : First (trial x) k) :
    dark x t ↔ 11*k+18≤t ∧ 7≤t%11 := by
  by_cases b : t<11*k+16
  · exact iff_of_false (prior a e b) (by omega)
  rw [final_test a e (by omega)]
  omega

theorem remembered (a : Armed x) (e : First (trial x) k) :
    status x t ↔ 11*k+10<t := by
  constructor
  · rintro ⟨u,l,g⟩
    have := (darkness a e).mp g
    omega
  intro l
  let u := 7-t%11
  have m : u≤7 := by unfold u;omega
  refine ⟨u,by omega,(darkness a e).mpr ?_⟩
  unfold u;omega

theorem past (a : Armed x) : status x t ↔ ∃ s,s<t ∧ reports x s := by
  by_cases g : ∃ j,trial x j=true
  · obtain ⟨j,e⟩ := earliest g
    rw [remembered a e]
    constructor
    · exact fun l => ⟨_,l,(a.word e).mpr rfl⟩
    rintro ⟨s,m,v⟩
    rwa [←(a.word e).mp v]
  have h (j : Nat) (_ : j<t+1) : trial x j=false :=
    Bool.eq_false_iff.mpr (fun m => g ⟨j,m⟩)
  apply iff_of_false
  · rintro ⟨u,l,v⟩
    exact early a h (by omega) v
  rintro ⟨s,_,v⟩
  obtain ⟨j,e,_⟩ := a.exact_word.mp v
  exact g ⟨_,e.1⟩

theorem port (a : Port.Primed x) : status x t ↔
    ∃ j,First (Port.issued x) j ∧ Port.arrival x j<t := by
  rw [past a.armed]
  constructor
  · rintro ⟨s,l,m⟩
    obtain ⟨j,e,h⟩ := (a.exact.2.2.2 s).mp m
    exact ⟨j,e,h ▸ l⟩
  rintro ⟨j,e,l⟩
  exact ⟨_,l,(a.exact.2.2.2 _).mpr ⟨j,e,rfl⟩⟩

end Rule30.Quick.Stop.Free.Trace
