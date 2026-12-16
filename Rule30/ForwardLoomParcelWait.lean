import Rule30.ForwardLoomParcelSignal

/-! Wait behind any even number of older compulsory pairs. Each
blank frame stores the same physical bit and costs 54 ticks. -/
namespace Rule30.ForwardLoom.Parcel
open Seam Cycle

def blanks (n : Nat) := List.replicate n false
def tape (k : Nat) := blanks (2*k)
def time (k : Nat) := 162+108*k
def trial (b flip : Bool) (k : Nat) := saved b flip (Parcel.tape k)

theorem atWrite (b : Bool) (k : Nat) :
    run (Parcel.input b (Parcel.tape k)) 76=trial b false k :=
  (writeRoute b _).eq

theorem editWrite (b : Bool) (k : Nat) :
    Parcel.edited b (Parcel.tape k)=trial b true k :=
  change b _

theorem blank (p o : Bool) : Walk (home p) (Cycle.frame o false) (home p) := by
  intro x m
  have g := Walk.join (remember p) (Walk.join (remember p) (remember p)) m
  cases o <;> exact g

theorem wait {x : Nat} {p : Bool} (h : low (home p) x) (k : Nat) (v : Word) :
    ∃y,low (home p) y ∧
      Route (Harvest.scan (blanks k++v) x) (27*k) (Harvest.scan v y) := by
  induction k generalizing x with
  | zero => exact ⟨x,h,Route.refl _⟩
  | succ k ih =>
    let w := blanks k++v
    let o := odd w.length
    have a := blank p o h
    obtain ⟨y,g,e⟩ := ih a.2
    refine ⟨y,g,?_⟩
    rw [blanks,List.replicate_succ,List.cons_append,Nat.mul_succ,Nat.add_comm,Harvest.expose]
    exact (Walk.motion (blank p o) (rhythmFrame _ _) (n:=27)
      (Cycle.size _ _) h (Harvest.rail w)).join e

theorem storage (b flip : Bool) (k : Nat) :
    low (home (!(b ^^ flip))) (release b flip (Parcel.tape k)) := by
  have a := released b flip (Parcel.tape k)
  rw [show Harvest.orientation (Parcel.tape k)=true by
    simp [Harvest.orientation,Parcel.tape,blanks,odd],Bool.xor_true] at a
  exact a

theorem parked (b flip : Bool) (k : Nat) :
    ∃y,low (home (!(b ^^ flip))) y ∧
      Route (trial b flip k) (43+54*k) (Harvest.lane Harvest.terminal y) := by
  obtain ⟨y,g,e⟩ := wait (storage b flip k) (2*k) []
  rw [List.append_nil,show 27*(2*k)=54*k by omega] at e
  exact ⟨y,g,(alignRoute b flip (Parcel.tape k)).join e⟩

theorem repeated (b flip : Bool) {j k : Nat} (l : j<2*k) :
    let X := run (trial b flip k) (86+54*j)
    Tour X (!(b ^^ flip)) ∧
    run X 12 4=(b ^^ flip) ∧ run X 15 1=(!(b ^^ flip)) := by
  let v := blanks (2*k-j-1)
  have e : Parcel.tape k=blanks j++false::v := by
    have add (a d : Nat) :
        List.replicate (a+d) false=List.replicate a false++List.replicate d false := by
      induction a with
      | zero => simp
      | succ a ih => rw [Nat.succ_add,List.replicate_succ,ih,List.replicate_succ,List.cons_append]
    unfold Parcel.tape v blanks
    rw [←List.replicate_succ,←add,show j+(2*k-j-1+1)=2*k by omega]
  obtain ⟨y,g,t⟩ := wait (storage b flip k) j (false::v)
  rw [←e] at t
  have r := (alignRoute b flip (Parcel.tape k)).join t
  have a : Tour (Harvest.scan (false::v) y) (!(b ^^ flip)) := by
    rw [Harvest.expose,Cycle.frame,Cycle.combine]
    exact tour g _ _
  have m := a.2.2.1
  simp only [east,List.cons.injEq,and_true,Bool.not_not] at m
  dsimp only
  rw [trial,show 86+54*j=2*(43+27*j) by omega,r.eq]
  exact ⟨a,m.2.2.2,a.2.2.2.2⟩

theorem ordinaryEnd (b : Bool) (k : Nat) :
    ∃y,low (home (!b)) y ∧
      Route (Parcel.input b (Parcel.tape k)) (81+54*k) (Harvest.lane Harvest.terminal y) := by
  obtain ⟨y,g,e⟩ := parked b false k
  rw [Bool.xor_false] at g
  rw [show 81+54*k=38+(43+54*k) by omega]
  exact ⟨y,g,(writeRoute b _).join e⟩

end Rule30.ForwardLoom.Parcel
