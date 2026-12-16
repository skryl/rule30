import Rule30.TrackChimeSlateCell

/-! An auxiliary one-bit return lane. Alarm and all selector logic
are in the added finite-state layer, not in the binary automaton. -/
namespace Rule30.TrackChime.Slate
open Divider (origin)
open HiddenTile.Ivy.Fifo (Word line)
set_option Elab.async false
set_option maxHeartbeats 400000

variable (p : CTS.Program) (w : Word)


/-- A source at column x=n−5 and tick t=n+2+j. -/
def source (t x : Nat) :=
  decide (x+7≤t) && fire p w (t-(x+7)) (x+5)

theorem physical (t x : Nat) (h : source p w t x=true) :
    test (run (Cone.row p w) t ↑x) (run (Cone.row p w) t (↑x+3))
      (run (Cone.row p w) t (↑x+4)) (run (Cone.row p w) t (↑x+5))=true := by
  simp only [source,fire,alarm,out,Bool.and_eq_true,decide_eq_true_eq] at h
  have r := h.2.1.2.2
  rw [sample,face,show x+5+(t-(x+7)+2)=t by omega,
    show ↑(x+5:Nat)-5=(x:Int) by omega,show ↑(x+5:Nat)-2=(x:Int)+3 by omega,
    show ↑(x+5:Nat)-1=(x:Int)+4 by omega,show ↑(x+5:Nat)=(x:Int)+5 by omega] at r
  exact r

theorem offset (j n : Nat) (h : fire p w j n=true) : 5≤n := by
  have v : out p w n j=true := ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp h).1).2
  obtain ⟨k,g,d,b⟩ := fired p w n j v
  have l : 7≤k := Nat.le_trans (by unfold origin Sieve.base;omega) g.1
  have e : 2^7≤n := Nat.le_of_dvd b (Nat.dvd_trans (Nat.pow_dvd_pow _ l) d)
  omega

def echo : Nat → Nat → Bool
  | 0,x => source p w 0 x
  | t+1,x => source p w (t+1) x || echo t (x+1)

theorem returnPath (t x : Nat) : echo p w t x=true ↔
    ∃k v,t=k+v ∧ source p w k (x+v)=true := by
  induction t generalizing x with
  | zero =>
    rw [echo]
    constructor
    · exact fun v => ⟨0,0,rfl,v⟩
    rintro ⟨k,v,l,h⟩
    rwa [show k=0 by omega,show v=0 by omega,Nat.add_zero] at h
  | succ t ih =>
    rw [echo,Bool.or_eq_true,ih]
    constructor
    · rintro (a|⟨k,v,l,h⟩)
      · exact ⟨_,0,rfl,a⟩
      exact ⟨k,v+1,by omega,by rw [show x+(v+1)=x+1+v by omega];exact h⟩
    rintro ⟨k,v,l,h⟩
    by_cases e : v=0
    · rw [show k=t+1 by omega,e,Nat.add_zero] at h
      exact .inl h
    exact .inr ⟨k,v-1,by omega,by rw [show x+1+(v-1)=x+v by omega];exact h⟩



def savings := 2*Sieve.rim p w+10

theorem observed (t : Nat) :
    echo p w t 0=Snap.echo p w (t+savings p w) 0 := by
  apply Bool.eq_iff_iff.mpr
  rw [returnPath,Snap.observed]
  have b : origin p w=Sieve.rim p w+7 := rfl
  unfold savings
  constructor
  · rintro ⟨k,x,r,g⟩
    rw [Nat.zero_add,source,Bool.and_eq_true,decide_eq_true_eq,same] at g
    exact ⟨_,_,by unfold Snap.report;omega,g.2⟩
  rintro ⟨j,n,r,g⟩
  rw [←same] at g
  have h := offset p w j n g
  unfold Snap.report at r
  refine ⟨n+(j+2),n-5,by omega,?_⟩
  rw [Nat.zero_add,source,show n-5+5=n by omega,show n+(j+2)-(n-5+7)=j by omega,
    g,decide_eq_true (by omega)]
  rfl

theorem repeated (cut : Nat) :
    (∃t,cut≤t ∧ echo p w t 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  rw [←Snap.repeated p w (cut+savings p w)]
  constructor
  · rintro ⟨t,l,r⟩
    exact ⟨_,by omega,(observed p w t).symm.trans r⟩
  rintro ⟨t,l,r⟩
  exact ⟨t-savings p w,by omega,by rw [observed,Nat.sub_add_cancel (by omega),r]⟩

theorem result :
    (∃t,echo p w t 0=true) ↔ Halts CTS.next CTS.halted (CTS.initial p w) := by
  simpa using repeated p w 0

variable {n : Nat} (q : Fin n → Two.Instr (Fin n)) (s : Two.Config (Fin n))

theorem universal :
    (∃t,echo Penta.Fixed.source (Penta.Fixed.input q s) t 0=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (result Penta.Fixed.source (Penta.Fixed.input q s)).trans (Penta.Fixed.correct q s)

theorem skipped (cut : Nat) :
    (∃t,cut≤t ∧ echo Penta.Fixed.source (Penta.Fixed.input q s) t 0=true) ↔
      Halts (Two.step q) (Two.stopped q) s :=
  (repeated Penta.Fixed.source (Penta.Fixed.input q s) cut).trans (Penta.Fixed.correct q s)

end Rule30.TrackChime.Slate
