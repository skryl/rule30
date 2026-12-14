import Rule30.ForwardStorageEncoding

/-!
A growing sequence of two-cell records. The last value written
chooses the next destination. Sweeps replay every old write in a
contiguous sequence of ordinary Rule 30 ticks. See FORWARD_STORAGE.md.
-/
namespace Rule30.Twin.Dual.Storage
open RingScan

def point (y : Row) (t j : Nat) := run y t ((t:Int)-↑j)

theorem on_row (x : Tape) (t : Nat) : point (row x) t=atTime x t := by
  funext j
  rw [point,atTime,Cascade.frame];simp

variable (w : Wall) (h : Pair) (u : List Pair)

theorem machine (n : Nat) :
    let x := (w.encoding original).row (pack (h::u))
    let p := installed u
    stamp n n=start n ∧ stamp n 0+2=finish n ∧ finish n<start (n+1) ∧
    ∀ i≤n,
      let t := stamp n i
      let v := stamp (n+1) (i+1)
      t-start n=v-start (n+1) ∧
      View (point x t) i (address h p i) (p i) ∧
      read (point x (t+1)) (base i)=p i ∧
      read (point x t) (base (i+1))=p (i+1) ∧
      Link (point x t) (point x v) i ∧
      (∀ j<width n,point x (v+2) j=point x t j) := by
  dsimp only
  rw [w.ordinary]
  refine ⟨earliest _,last_time _,interval _,?_⟩
  intro i a
  rw [on_row,on_row,on_row,on_row]
  exact ⟨(same_delay _ _).symm,swept _ _ a,one_tick _ _ a,next_record _ _ a,
    coupled _ _ a,fun _ b => restored _ _ a _ b⟩

variable {n i k m : Nat}

/-- Two ordinary runs differing at exactly one physical site at the comparison tick. -/
theorem one_physical_site (a : i≤n) (s : Bool) (j : Int) :
    let t := stamp n i
    let e := toggle s (result h (installed u) i)
    let x := (w.encoding (fun h u => prepared h u n)).row (pack (h::u))
    let y := (w.encoding (fun h u => comparison h u n i e)).row (pack (h::u))
    run y t j=if j=(t:Int)-↑(port i s) then !(run x t j) else run x t j := by
  have at_site (x : Tape) : run (row x) (stamp n i) j=
      row (atTime x (stamp n i)) (j-↑(stamp n i)) := by
    rw [RingScan.saved,show j-↑(stamp n i)+↑(stamp n i)=j by omega]
  dsimp only
  rw [w.altered,w.primed,at_site,at_site,row,row]
  by_cases b : j-↑(stamp n i)>0
  · rw [if_pos b,if_pos b,if_neg (by omega)]
  rw [if_neg b,if_neg b]
  have z := one_site h (installed u) a s (-(j-↑(stamp n i))).toNat
  dsimp only at z
  rw [z]
  split <;> split <;> first | rfl | omega

/-- With automatic following records the one-site distinction is visible
at every future allocation exactly when the chosen cell was changed. -/
theorem all_future (a : i≤n) (b : i+1+k≤m) (c : u.length≤i+1) (s : Bool) :
    let p := installed u
    let t := dateAfter n m (i+1+k)
    let e := toggle s (result h p i)
    let x := (w.encoding (fun h u => prepared h u n)).row (pack (h::u))
    let y := (w.encoding (fun h u => comparison h u n i e)).row (pack (h::u))
    read (point y t) (base (i+1+k))≠read (point x t) (base (i+1+k)) ↔ s=address h p i := by
  dsimp only
  rw [w.altered,w.primed,on_row,on_row,back_on_clock]
  exact sensitive h (installed u) a b (fun _ _ => ended u _ (by omega)) s

end Rule30.Twin.Dual.Storage
