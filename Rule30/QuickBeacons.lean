import Rule30.QuickRoute
import Rule30.QuickActivity

/-!
A separate pair of stationary detectors distinguishes the two choices
forever. The selected stream has a report in every seventeen rounds
and a miss in every nine. The opposite stream cannot report.
-/
namespace Rule30.Quick.Route

def fromSite (west : Bool) : Nat := if west then 5 else 4
def prior (west : Bool) : Nat := if west then 3 else 11
def tag (west : Bool) : Nat := if west then 28 else 7276

def beacon (west : Bool) : Detector :=
  ⟨fromSite west,List.ofFn (fun i : Fin (prior west+2) => (tag west).testBit i.val),
    by simp⟩

theorem tagAt (w : Bool) : fromSite w+prior w=spot w := by cases w <;> rfl

theorem matchTag (x : Row) (w : Bool) : (beacon w).fires x ↔
    ∀ i : Fin (prior w+2), x (↑(fromSite w)+↑i.val)=(tag w).testBit i.val := by
  constructor
  · intro h i
    have e := h ⟨i.val,by simp [beacon,i.isLt]⟩
    simpa only [beacon,List.get_eq_getElem,List.getElem_ofFn] using e
  intro h i
  have e := h ⟨i.val,by simpa [beacon] using i.isLt⟩
  simpa only [beacon,List.get_eq_getElem,List.getElem_ofFn] using e

variable {x : Row} {w : Bool} {s : Nat}

private theorem ones (w : Bool) :
    (tag w).testBit (prior w-1)=true ∧ (tag w).testBit (prior w)=true ∧
    (tag w).testBit (prior w+1)=true := by cases w <;> decide

private theorem face6 : ∀ w : Bool, ∀ i : Fin (prior w+1),
    wall 6 (prior w-i.val)=(tag w).testBit i.val := by decide +kernel

private theorem excludes : ∀ w : Bool, ∀ d : Fin 8,
    ¬∀ i : Fin (prior (!w)+2), fromSite (!w)+i.val≤spot w →
      wall d.val (spot w-(fromSite (!w)+i.val))=(tag (!w)).testBit i.val := by
  decide +kernel

theorem Mounted.sum (p : Mounted x w s) (r : Ready s) (t : Nat) :
    (beacon w).fires (run x t) ↔ Quick.sum.fires (run (row s) t) := by
  rw [matchTag]
  have d := tagAt w
  have k : 1≤prior w := by cases w <;> decide
  have atSite (i : Nat) :
      run x t (↑(fromSite w)+↑i)=run (row s) t (↑i-↑(prior w)) := by
    rw [p.atIndex,show (↑(fromSite w):Int)+↑i-↑(spot w)=↑i-↑(prior w) by omega]
  obtain ⟨z0,z1,z2⟩ := ones w
  constructor
  · intro h
    have v (i : Nat) (hi : i<prior w+2) : run (row s) t (↑i-↑(prior w))=(tag w).testBit i :=
      (atSite i).symm.trans (h ⟨i,hi⟩)
    have a := v _ (show prior w-1<prior w+2 by omega)
    have b := v _ (show prior w<prior w+2 by omega)
    have c := v _ (show prior w+1<prior w+2 by omega)
    rw [show (↑(prior w-1:Nat):Int)-↑(prior w)= -1 by omega,z0] at a
    rw [Int.sub_self,z1] at b
    rw [show (↑(prior w+1:Nat):Int)-↑(prior w)=1 by omega,z2] at c
    exact (sum_iff _).mpr ⟨a,b,c⟩
  intro h i
  rw [atSite]
  have hit := (sum_iff _).mp h
  by_cases low : i.val≤prior w
  · have f := r.sums (t/8) (t%8) (by omega)
    rw [show 8*(t/8)+t%8=t by omega] at f
    have et := (f.mp h).1
    have e : t=8*(t/8)+6 := by omega
    rw [e,r.phase _ _ (by decide),left _ _ (by omega),
      show (-(↑i.val-↑(prior w):Int)).toNat=prior w-i.val by omega]
    exact face6 w ⟨i.val,by omega⟩
  rw [show i.val=prior w+1 by omega,show (↑(prior w+1:Nat):Int)-↑(prior w)=1 by omega,z2]
  exact hit.2.2

theorem Mounted.dark (p : Mounted x w s) (r : Ready s) (t : Nat) :
    ¬(beacon (!w)).fires (run x t) := by
  intro h
  apply excludes w ⟨t%8,by omega⟩
  intro i a
  have e := (matchTag _ _).mp h i
  rw [p.atIndex,show t=8*(t/8)+t%8 by omega,r.phase _ _ (by omega),
    left _ _ (by omega),show (-(↑(fromSite (!w))+↑i.val-↑(spot w):Int)).toNat=
      spot w-(fromSite (!w)+i.val) by omega] at e
  exact e

theorem Mounted.ongoing (p : Mounted x w s) (r : Ready s) (n : Nat) :
    (∃ i, n≤i ∧ i<n+17 ∧ transfer (word s i)=true ∧
      (beacon w).fires (run x (8*i+6))) ∧
    (∃ i, n≤i ∧ i<n+9 ∧ ¬(beacon w).fires (run x (8*i+6))) := by
  obtain ⟨⟨i,a,b,v,h⟩,⟨j,c,d,u⟩⟩ := r.ongoing n
  exact ⟨⟨i,a,b,v,(p.sum r _).mpr h⟩,⟨j,c,d,fun z => u ((p.sum r _).mp z)⟩⟩

abbrev Lit (x : Nat) (w : Bool) :=
  ∀ i : Fin (prior w+2), x.testBit (fromSite w-1+i.val)=(tag w).testBit i.val

theorem lit {y : Nat} {a b : Bool} (p : Prepared y w a b) (v : Bool) (t : Nat) (ht : t<37) :
    (beacon v).fires (run (Watched.state 0 y) t) ↔ Lit (sweep y t) v := by
  rw [matchTag,p.atTime _ (by omega)]
  have k : 1≤fromSite v := by cases v <;> decide
  apply forall_congr'
  intro i
  rw [show (↑(fromSite v):Int)+↑i.val=1+↑(fromSite v-1+i.val:Nat) by omega,Watched.right]

theorem litAgree {u v : Nat} (p : Agree u v 20) (s : Bool) : Lit u s ↔ Lit v s := by
  have k : fromSite s+prior s≤15 := by cases s <;> decide
  apply forall_congr'
  intro i
  rw [p _ (by omega)]

theorem prefixSame {u v d : Nat} (p : Agree u v (20+d)) :
    Agree (sweep u d) (sweep v d) 20 := by
  suffices ∀ n k : Nat, Agree u v (n+k) → Agree (sweep u k) (sweep v k) n from this 20 d p
  intro n k
  induction k generalizing n with
  | zero => intro h; exact h
  | succ k ih =>
    intro h
    rw [sweep,sweep]
    exact (ih (n+1) (by rw [show n+1+k=n+(k+1) by omega];exact h)).tick _

end Rule30.Quick.Route
