import Rule30.CompassBellCrestTempoFieldCarryDuetRaw

/-! Only five raw bits from one cell are needed. A change in the first and last operand
samples and a change in the two returned selectors identify the phase. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
open Pulse (Word)
open Recur
open Choral
open Lilt (pulse)
open Echo (Pattern)


def alarm (r : Nat → Row) (t : Nat) :=
  period*4+793≤t ∧ Ping.atSite r (t-period*4-793)=true ∧
    Ping.atSite r (t-period*3-793)=true ∧
    Ping.atSite r (t-period*2-793)=false ∧ Ping.changed r t 2

variable {m v u : Menu} {k t i j : Nat} {r : Nat → Row}

theorem phase (h : Track r m v) (g : alarm r t) : ∃k,4≤k ∧ t=pulse k := by
  obtain ⟨q,_,b,c,d⟩ := g
  have p : Ping.changed r (t-period*2-793) 1 := by
    refine ⟨by omega,?_⟩
    rw [show t-period*2-793-period*1=t-period*3-793 by omega,b,c]
    decide
  obtain ⟨l,f,_,s,a,e⟩ := h.locate p
  obtain ⟨k,z,_,rfl,m,n⟩ := h.locate d
  have y := Ping.isolated e n a m (k:=l+2) (n:=k) (by unfold period at *;omega)
  exact ⟨k,by unfold period at *;omega,by unfold pulse;omega⟩

theorem looks (h : Track r m v) (l : 4≤k) :
    alarm r (pulse k) ↔ m (k-4)=false ∧ m (k-3)=false ∧ m (k-2)=true ∧ v (k-1)≠v k := by
  have q : period*4+793≤pulse k := by unfold pulse period;omega
  rw [alarm,and_iff_right q,show pulse k-period*4=pulse (k-4) by unfold pulse period;omega,
    show pulse k-period*3=pulse (k-3) by unfold pulse period;omega,
    show pulse k-period*2=pulse (k-2) by unfold pulse period;omega,h.operand,h.operand,h.operand,
    Ping.changed,and_iff_right (show period*2≤pulse k by omega),
    show pulse k-period*2=pulse (k-2) by unfold pulse period;omega,h.result,h.result]
  have p : emits v false k≠emits v false (k-2) ↔ v (k-1)≠v k := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2≤k by omega)
    rw [show 2+j=j+2 by omega,Nat.add_sub_cancel,show j+2-1=j+1 by omega,
      emits,emits,Recur.state,Recur.state]
    cases Recur.state v false (j+1) <;> cases v (j+1) <;> cases v (j+2) <;> decide
  simp [p]

theorem hits (h : Track r m v) (p : packet m) (s : packet v) (t : Nat) :
    alarm r t ↔ ∃i,t=stamp i ∧ v (6*i+4)≠v (index i) := by
  constructor
  · intro g
    obtain ⟨k,l,rfl⟩ := phase h g
    obtain ⟨a,b,c,d⟩ := (looks h l).mp g
    obtain ⟨i,q⟩ := place p s l a b c d
    exact ⟨i,by rw [stamp,q],by rwa [show k-1=6*i+4 by unfold index at q;omega,q] at d⟩
  rintro ⟨i,rfl,d⟩
  rw [stamp,looks h (by unfold index;omega),show index i-4=6*i+1 by unfold index;omega,
    show index i-3=6*i+2 by unfold index;omega,
    show index i-2=6*i+3 by unfold index;omega,show index i-1=6*i+4 by unfold index;omega]
  exact ⟨(p i).2.1,(p i).2.2.1,(p i).2.2.2,d⟩

def install (u v : Menu) := Choral.initial (wire u v) false

theorem stream (u v : Menu) (t : Nat) :
    alarm (run (install u v)) t ↔ ∃i,t=stamp i ∧ u i≠v i := by
  simp [install,hits (usual _) (formed u v) (formed u v),left,right]

theorem agrees (u v : Menu) (t : Nat) :
    alarm (run (install u v)) t ↔ test (run (install u v)) t :=
  (stream _ _ _).trans (decodes (Echo.installed _ false) _).symm

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Carry.Duet
