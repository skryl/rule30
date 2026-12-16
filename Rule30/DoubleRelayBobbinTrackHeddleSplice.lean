import Rule30.DoubleRelayBobbinTrackHeddleEdit

/-! Both marker lengths run from the first available tick. A live
edit does not require any reset period or suppressed observations. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Heddle
set_option Elab.async false

namespace Read

/-- The tick t is the answer immediately after the announcing word. -/
def noticed (v : Nat → Bool) (t : Nat) : Prop :=
  (∃i,t=i+3 ∧ v i=true ∧ v (i+1)=true ∧ v (i+2)=false) ∨
  (∃i,t=i+8 ∧ v i=true ∧ v (i+1)=false ∧ v (i+2)=false ∧ v (i+3)=false ∧
     v (i+4)=true ∧ v (i+5)=false ∧ v (i+6)=false ∧ v (i+7)=false)

theorem Legal.exact {v : Nat → Bool} (h : Legal v) (t : Nat) :
    noticed v t ↔ 0<t ∧ t%11=0 := by
  constructor
  · rintro (⟨i,rfl,a,b,c⟩|⟨i,rfl,g⟩)
    · have := h.short a b c;omega
    have := (h.marker i).mp (Or.inr g)
    omega
  rintro ⟨a,b⟩
  have f := (h.marker (t-8)).mpr (by omega)
  rcases f with g|g
  · exact Or.inl ⟨t-8+5,by omega,g⟩
  exact Or.inr ⟨t-8,by omega,g⟩

end Read

variable {x y : Row}

/-- The intervening row y is prescribed at the return and the
earlier physical history remains in the detector. -/
def splice (x y : Row) (n t : Nat) :=
  if t<11*n then sample x t else sample y (t-11*n)

theorem Ready.splice (h : Ready x) {n : Nat}
    (g : ∀i<2,y i=run x (11*n) i) (t : Nat) :
    Read.noticed (Heddle.splice x y n) t ↔ 0<t ∧ t%11=0 :=
  ((Read.initial h).join (Read.initial ((h.returning n).replace g)) n).exact t

theorem Ready.signal (h : Ready x) (t : Nat) :
    Read.noticed (sample x) t ↔ 0<t ∧ t%11=0 :=
  (Read.initial h).exact t

theorem Ready.readout (h : Ready x) (t : Nat) (b : Bool) :
    Read.noticed (sample x) t ∧ sample x t=b ↔
    ∃n,t=11*(n+1) ∧ update (sample x (11*n)) (fresh x n)=b := by
  rw [h.signal]
  constructor
  · rintro ⟨⟨a,g⟩,e⟩
    refine ⟨t/11-1,by omega,?_⟩
    rw [sample,←h.loop,show 11*(t/11-1+1)=t by omega]
    exact e
  rintro ⟨n,rfl,e⟩
  rw [sample,h.loop]
  exact ⟨by omega,e⟩

/-- This includes the marker preceding the changed bit and all
overlapping windows afterward. -/
theorem Ready.edited (h : Ready x) (n : Nat) (b : Bool) :
    let y := Heddle.set (run x (11*(n+1))) b
    let v := Heddle.splice x y (n+1)
    v (11*(n+1))=b ∧ (∀t,Read.noticed v t ↔ 0<t ∧ t%11=0) ∧
      v (11*(n+1)+1)= !(b || run x (11*(n+1)) 3) := by
  refine ⟨?_,fun t => h.splice (n:=n+1) ?_ t,?_⟩
  · simp [Heddle.splice,sample,run,Heddle.set]
  · intro i l;rw [Heddle.set,if_neg (by omega)]
  simp only [Heddle.splice,if_neg (show ¬11*(n+1)+1<11*(n+1) by omega),
    show 11*(n+1)+1-11*(n+1)=1 by omega]
  exact ((h.returning (n+1)).causal b).1

end Rule30.DoubleRelay.Bobbin.Track.Heddle
