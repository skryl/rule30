import Rule30.TrackSpoolQuotientDelayPaceLine

/-!
An exact 34-tick weighted delay emitted as a phase-30 high pulse.
The bank uses up to 67 neutral slots to make the earliest contact
a multiple of 68. Its quotient and parity therefore have fixed
origins independent of the data and the receiver.
-/
namespace Rule30.TrackSpool.Quotient.Delay.Pace
open HiddenFollow.Phase
open Bridge (Arrival)

def padding (v : Code) := 29*(2759+base v)%68
def tail (v : Code) : Code := List.replicate (padding v) (0,false)
def pack (v : Code) := v++tail v
def age (v : Code) := (2759+base (pack v))/68
def top (j : Int) (v : Code) := j+1194+↑(width (pack v))
def prep (x : Row) (j : Int) (v : Code) :=
  Tally.patch x (j+1194) (46+shift (pack v)) [.sample]
def signal (x : Row) (j : Int) (v : Code) :=
  boot (mount (prep x j v) (top j v) 46 (pack v)) (top j v)

theorem size (v : Code) :
    bound (pack v)=bound v ∧ sum (pack v)=sum v ∧ (pack v).length=v.length+padding v := by
  obtain ⟨_,_,_,c,d,_⟩ := Delay.add v (tail v)
  obtain ⟨a,b⟩ := blank (padding v)
  unfold pack tail at *
  rw [c,d,a,b,List.length_append,List.length_replicate]
  exact ⟨rfl,rfl,rfl⟩

theorem dimensions (v : Code) :
    2759+base (pack v)=68*age v ∧ (46+shift (pack v)+13)%34=30 ∧
    width (pack v)=8649*(v.length+padding v)+6177*bound v ∧ padding v<68 := by
  obtain ⟨a,_,b⟩ := size v
  have f : 2759+base (pack v)=68*age v := by
    rw [age,base,a,b,padding,base]
    omega
  refine ⟨f,?_,by rw [width,a,b],Nat.mod_lt _ (by decide)⟩
  rw [base] at f
  rw [shift]
  omega

theorem mounted (x : Row) (j : Int) (v : Code) :
    Pulse (signal x j v) (top j v) 46 1854 ∧
    Ready (signal x j v) (prep x j v) (top j v) 46 (pack v) :=
  ⟨start _ _,fun i l => lower _ _ i l⟩

theorem intact (x : Row) (j : Int) (v : Code) (i : Int) (l : i<j+1194) :
    signal x j v i=prep x j v i := by
  rw [signal,lower _ _ _ (by unfold top;omega)]
  exact west _ _ _ _ _ (by unfold top;omega)

theorem left (x : Row) (j : Int) (v : Code) (i : Int) (l : i<j) :
    signal x j v i=x i := by
  rw [intact _ _ _ _ (by omega)]
  apply Tally.untouched
  rw [show Tally.width [.sample]=1194 by rfl]
  omega

theorem right (x : Row) (j : Int) (v : Code) (i : Int) (l : top j v+2521≤i) :
    signal x j v i=false := by
  rw [signal,boot,fill,if_neg (by omega),if_pos (by omega)]
  have e : State.high.code%2^49=State.high.code := by decide
  rw [←e,Nat.testBit_mod_two_pow,decide_eq_false (by omega),Bool.false_and]

theorem arrives (x : Row) (j : Int) (v : Code) :
    Arrival (signal x j v) j 30 .high (34*(2*age v+(bound v-sum v))) := by
  obtain ⟨h,a⟩ := mounted x j v
  have e := (split (u:=pack v) (v:=[]) h (by simpa using a)).1
  rw [top,Int.add_sub_cancel] at e
  have d : Tally.Placed (signal x j v) (j+1194) (46+shift (pack v)) [.sample] :=
    (Tally.installed x _ _ _).congr (fun i l => (intact x j v i l).symm)
  rw [Tally.Placed] at d
  have r := Tally.Section.pass d.1 e rfl
  have f := dimensions v
  rw [show j+1194-↑Tally.Section.sample.size=j by
      rw [show Tally.Section.sample.size=1194 by rfl];omega,
    show Tally.Section.sample.advance=13 by rfl,
    show Tally.Section.sample.dest .low=.high by rfl,
    show Tally.Section.sample.cost .low=883 by rfl,cost,(size v).1,(size v).2.1,
    show 1854+(base (pack v)+34*(bound v-sum v))+22+883=34*(2*age v+(bound v-sum v)) by
      omega] at r
  refine ⟨?_,r.2.1,by have := r.2.2;omega⟩
  intro i l
  exact (r.1 i l).rephase (by omega)

end Rule30.TrackSpool.Quotient.Delay.Pace
