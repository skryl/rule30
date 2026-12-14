import Rule30.PairOrbit

/-!
Uniform exteriors for the four choices of the initial register pair.
The command program may be any ultimately periodic stream.
-/
namespace Rule30.Rotor.Front.Pair
open Ruler

variable {p q : Program} {s : State} {y : Row} {i h : Nat}

theorem minimum (c : Bool) : 243≤width c := by cases c <;> decide

theorem material_eq (d : Nat) (e : ∀ t, 243*t≤d → p (i+t)=q (h+t)) :
    material p i d=material q h d := by
  induction d using Nat.strongRecOn generalizing i h with
  | ind d ih =>
    have h0 := e 0 (by omega)
    simp only [Nat.add_zero] at h0
    rw [material.eq_1 p i d,material.eq_1 q h d,h0]
    split
    · rfl
    · have a : material p (i+1) (d-width (q h))=material q (h+1) (d-width (q h)) := by
        apply ih _ (by have := minimum (q h); omega)
        intro t u
        rw [show i+1+t=i+(t+1) by omega,show h+1+t=h+(t+1) by omega]
        exact e _ (by have := minimum (q h); omega)
      rw [a]
      congr 3
      funext j
      split
      · split
        · exact ih _ (by omega) (fun _ t => e _ (by omega))
        rfl
      rfl

theorem more (p : Program) (m l : Nat) (pos : 0<l) :
    cost width p m<cost width p (m+l) := by
  have extraSlots (n : Nat) : cost width p m+n≤cost width p (m+n) := by
    induction n with
    | zero => simp
    | succ n ih => rw [← Nat.add_assoc m n 1,cost];have : 0<width (p (m+n)) := width_pos _
                   omega
  have := extraSlots l;omega

theorem Active.periodic (a : Active p 0 s y) (m l : Nat) (pos : 0<l)
    (rep : ∀ n, m≤n → p (n+l)=p n) : Pulse.eventuallyRepeats y := by
  have gap := more p m l pos
  apply Pulse.half_period (cost duration p (m+l)) (cost duration p m)
    (cost width p (m+l)-cost width p m) (-2457-↑(cost width p (m+l))) (by omega)
  intro j lo
  let k := j+↑(cost width p (m+l))
  have b : k< -2457 := by unfold k;omega
  have u := (a.orbit (m+l)).2 _ b
  have v := (a.orbit m).2 _ b
  rw [stage,shift,show k+ -↑(cost width p (m+l))=j by unfold k;omega] at u
  rw [stage,shift,show k+ -↑(cost width p m)=
      j+↑(cost width p (m+l)-cost width p m:Nat) by unfold k;omega] at v
  rw [u,v]
  exact material_eq _ (fun t _ => by
    rw [show m+l+t=m+t+l by omega];exact rep _ (by omega))


def small (p : Program) (s : State) : Row := fun j =>
  if j< -2380 then start p s j else false

theorem local_width (s : State) : span s+(group s).width≤77 := by
  rcases s with ⟨_|_,_|_⟩ <;> decide +kernel

theorem compact (p : Program) (s : State) : Active p 0 s (small p s) := by
  obtain ⟨⟨a,k,lk,g⟩,r⟩ := initial p s
  have bound := local_width s
  refine ⟨⟨fun i hi => ?_,k,lk,fun i hi => ?_⟩,fun j lo => ?_⟩
  · exact (if_pos (show (-2457:Int)+↑i< -2380 by omega)).trans (a i hi)
  · exact (if_pos (show (-2457:Int)+↑(span s)+i< -2380 by omega)).trans (g i hi)
  · exact (if_pos (show j< -2380 by omega)).trans (r j lo)

def seed (p : Program) (s : State) := shift (small p s) (-2456)

theorem left (p : Program) (s : State) (j : Int) (lo : j< -1) :
    seed p s j=material p 0 (-2-j).toNat := by
  rw [seed,shift,small,if_pos (by omega),start,if_pos (by omega)]
  unfold Pulse.address;congr 1;omega

theorem right (p : Program) (s : State) (j : Int) (hi : 76≤j) : seed p s j=false := by
  rw [seed,shift,small,if_neg (by omega)]

theorem common (p : Program) (m l : Nat) (pos : 0<l) (rep : ∀ n, m≤n → p (n+l)=p n) :
    ∃ (cut : Int) (d : Nat), 0<d ∧ ∀ s : State,
      (∀ j<cut, seed p s (j-d)=seed p (false,false) j) ∧
      (∀ j, 76≤j → seed p s j=false) := by
  obtain ⟨k,d,h,e⟩ := (compact p (false,false)).periodic m l pos rep
  refine ⟨min (-1) (k+2456),d,h,fun s => ⟨fun j lo => ?_,right _ _⟩⟩
  rw [left _ _ _ (by omega),← left _ (false,false) _ (by omega),seed,shift,shift,
      show j-↑d+ -2456=j+ -2456-d by omega,e _ (by omega)]

theorem translated (y : Row) (q : Int) (t : Nat) (j : Int) :
    run (shift y q) t j=run y t (j+q) := by
  have c := congrFun (move y q t) (j-t)
  rw [frame,shift,frame,Int.sub_add_cancel,show j-↑t+q+t=j+q by omega] at c
  exact c

def atSite (p : Program) (n : Nat) := site p n+2456

theorem observe (p : Program) (s : State) (n : Nat) :
    sample (seed p s) (cost duration p n) (atSite p n)=state p s n ∧
    run (seed p s) (cost duration p n) (atSite p n-29)=p n := by
  rw [seed,sample,translated,translated,translated,atSite,
      show site p n+2456+ -2456=site p n by omega,
      show site p n+2456+34+ -2456=site p n+34 by omega,
      show site p n+2456-29+ -2456=site p n-29 by omega]
  exact read (compact p s) n

def finite (p : Program) (s : State) (n : Nat) : Row := fun j =>
  if j< -1-↑(cost width p n) then false else seed p s j

theorem patch (p : Program) (s : State) (n : Nat) (j : Int)
    (outside : j< -1-↑(cost width p n) ∨ 76≤j) : finite p s n j=false := by
  unfold finite
  split
  · rfl
  exact right _ _ _ (by omega)

theorem replay (p : Program) (s : State) {k n : Nat} (le : k≤n) :
    sample (finite p s n) (cost duration p k) (atSite p k)=state p s k := by
  have u : cost width p k≤cost width p n := by
    by_cases e : k=n
    · rw [e];exact Nat.le_refl _
    have v := more p k (n-k) (by omega)
    rw [show k+(n-k)=n by omega] at v;omega
  rw [← (observe _ _ _).1,sample,sample]
  congr 1 <;> apply light_cone <;> intro j lo hi <;>
    exact if_neg (by unfold atSite site at lo;omega)

end Rule30.Rotor.Front.Pair
