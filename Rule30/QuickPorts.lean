import Rule30.QuickCone

/-!
Two positions on one left background can support the eight-tick
controller. The detectors use different clock signatures so the
unused detector stays silent forever.
-/
namespace Rule30.Quick.Route

def spot (west : Bool) : Nat := if west then 8 else 15
def start (west : Bool) : Nat := if west then 6 else 7
def back (west : Bool) : Nat := if west then 2 else 8
def bits (west : Bool) : Nat := if west then 3 else 212

def port (west : Bool) : Detector :=
  ⟨start west,List.ofFn (fun i : Fin (back west+3) => (bits west).testBit i.val),
    by simp⟩

theorem address (w : Bool) : start w+back w=spot w := by cases w <;> rfl

theorem seen (x : Row) (w : Bool) : (port w).fires x ↔
    ∀ i : Fin (back w+3), x (↑(start w)+↑i.val)=(bits w).testBit i.val := by
  constructor
  · intro h i
    have e := h ⟨i.val,by simp [port,i.isLt]⟩
    simpa only [port,List.get_eq_getElem,List.getElem_ofFn] using e
  intro h i
  have e := h ⟨i.val,by simpa [port] using i.isLt⟩
  simpa only [port,List.get_eq_getElem,List.getElem_ofFn] using e

def Mounted (x : Row) (w : Bool) (s : Nat) : Prop :=
  ∀ i : Int, x (↑(spot w)+i)=row s i

variable {x : Row} {w : Bool} {s : Nat}

theorem Mounted.play (p : Mounted x w s) (t : Nat) :
    ∀ i : Int, run x t (↑(spot w)+i)=run (row s) t i := by
  induction t with
  | zero => exact p
  | succ t ih =>
    intro i
    rw [run,run,step,step,show ↑(spot w)+i-1=↑(spot w)+(i-1) by omega,
      show ↑(spot w)+i+1=↑(spot w)+(i+1) by omega,ih,ih,ih]

theorem Mounted.atIndex (p : Mounted x w s) (t : Nat) (i : Int) :
    run x t i=run (row s) t (i-↑(spot w)) := by
  have e := p.play t (i-↑(spot w))
  rw [show ↑(spot w)+(i-↑(spot w))=i by omega] at e
  exact e

private theorem suffixZero (w : Bool) :
    (bits w).testBit (back w)=false ∧ (bits w).testBit (back w+1)=false ∧
    (bits w).testBit (back w+2)=false := by cases w <;> decide

private theorem face : ∀ w : Bool, ∀ i : Fin (back w+1),
    wall 7 (back w-i.val)=(bits w).testBit i.val := by decide +kernel

private theorem wrong : ∀ w : Bool, ∀ d : Fin 8,
    ¬∀ i : Fin (back (!w)+3), start (!w)+i.val≤spot w →
      wall d.val (spot w-(start (!w)+i.val))=(bits (!w)).testBit i.val := by
  decide +kernel

theorem Mounted.rightPort (p : Mounted x w s) (r : Ready s) (t : Nat) :
    (port w).fires (run x t) ↔ alarm.fires (run (row s) t) := by
  rw [seen]
  have d := address w
  have atSite (i : Nat) :
      run x t (↑(start w)+↑i)=run (row s) t (↑i-↑(back w)) := by
    rw [p.atIndex,show (↑(start w):Int)+↑i-↑(spot w)=↑i-↑(back w) by omega]
  obtain ⟨z0,z1,z2⟩ := suffixZero w
  constructor
  · intro h
    have v (i : Nat) (hi : i<back w+3) : run (row s) t (↑i-↑(back w))=(bits w).testBit i :=
      (atSite i).symm.trans (h ⟨i,hi⟩)
    have a := v _ (show back w<back w+3 by omega)
    have b := v _ (show back w+1<back w+3 by omega)
    have c := v _ (show back w+2<back w+3 by omega)
    rw [Int.sub_self,z0] at a
    rw [show (↑(back w+1:Nat):Int)-↑(back w)=1 by omega,z1] at b
    rw [show (↑(back w+2:Nat):Int)-↑(back w)=2 by omega,z2] at c
    exact (gate_iff false _).mpr ⟨a,b,c⟩
  intro h i
  rw [atSite]
  have hit := (gate_iff false _).mp h
  by_cases low : i.val≤back w
  · obtain ⟨n,e,_⟩ := (r.reports t).mp h
    rw [e,r.phase _ _ (by decide),left _ _ (by omega),
      show (-(↑i.val-↑(back w):Int)).toNat=back w-i.val by omega]
    exact face w ⟨i.val,by omega⟩
  by_cases m : i.val=back w+1
  · rw [m,show (↑(back w+1:Nat):Int)-↑(back w)=1 by omega,z1];exact hit.2.1
  rw [show i.val=back w+2 by omega,show (↑(back w+2:Nat):Int)-↑(back w)=2 by omega,z2]
  exact hit.2.2

theorem Mounted.otherPort (p : Mounted x w s) (r : Ready s) (t : Nat) :
    ¬(port (!w)).fires (run x t) := by
  intro h
  apply wrong w ⟨t%8,by omega⟩
  intro i a
  have e := (seen _ _).mp h i
  rw [p.atIndex,show t=8*(t/8)+t%8 by omega,r.phase _ _ (by omega),
    left _ _ (by omega),show (-(↑(start (!w))+↑i.val-↑(spot w):Int)).toNat=
      spot w-(start (!w)+i.val) by omega] at e
  exact e

theorem Mounted.reports (p : Mounted x w s) (r : Ready s) (u : Bool) (t : Nat) :
    (port u).fires (run x t) ↔ u=w ∧ ∃ n, t=8*n+7 ∧ done (word s n) := by
  by_cases h : u=w
  · rw [h,p.rightPort r,r.reports];simp
  have q : u=(!w) := by cases u <;> cases w <;> simp_all
  exact iff_of_false (q.symm ▸ p.otherPort r t) (fun v => h v.1)

end Rule30.Quick.Route
