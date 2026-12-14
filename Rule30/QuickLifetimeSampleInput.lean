import Rule30.QuickLifetimeSampleResult

/-!
The control source is independent of all operands. A finite-state
bound gives an ultimately periodic background even for the phase
where the literal inputs are installed.
-/
namespace Rule30.Quick.Seven.Sampler
open FiniteDriver (Machine)
open Decade (Rail rewind)
open Jump (saved)

private theorem concatenate (r : Rail) (t m n : Nat) :
    rewind r schedule t (m+n)=rewind (rewind r schedule (t+m) n) schedule t m := by
  induction m generalizing t with
  | zero => rw [Nat.zero_add];rfl
  | succ m ih =>
    rw [Nat.succ_add,rewind,rewind,ih,show t+1+m=t+(m+1) by omega]

def rotated := (driver 24 30).comp (driver 0 24)

private theorem point : rotated.run (current 24)=current 24 := by
  have p : rewind (current 24) schedule 0 24=rail := by
    rw [←fixed,concatenate rail 0 24 30]
    rfl
  rw [rotated,Machine.combine,scan,scan,p]
  rfl

private theorem unique (m : Machine) (h : m.delayed) (v : Rail) (e : m.run v=v) :
    m.source=v := by
  have q (n : Nat) : m.history v n=m.feedback n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have z := congrFun e n
      rw [Machine.run,h,ih] at z
      rw [Machine.history,ih,←z]
      rfl
  funext i
  have z := congrFun e i
  rw [Machine.run,h,q] at z
  exact z

def Periodic (k d : Nat) := ∀ i, k≤i → current 24 (i+d)=current 24 i

theorem periodic_input :
    ∃ k d : Nat, 0<d ∧ k+d≤rotated.state.count ∧ Periodic k d := by
  have p := unique rotated (fun _ _ => rfl) (current 24) point
  have q := rotated.periodic
  rw [p] at q
  exact q

variable {k d : Nat}

private theorem reduced (r : Periodic k d) (a : 0<d) (i : Nat) :
    current 24 (i%d+k)=current 24 (i+k) := by
  by_cases h : i<d
  · rw [Nat.mod_eq_of_lt h]
  rw [Nat.mod_eq_sub_mod (Nat.le_of_not_lt h),reduced r a (i-d),
    ←r (i-d+k) (by omega),show i-d+k+d=i+k by omega]
termination_by i

def size (k : Nat) (w : List Bool) := k+114+(w.drop 3).length
def origin (k : Nat) : Int := 1-↑k
def body (w : List Bool) :=
  seed (w[0]?.getD false) (w[1]?.getD false) (w[2]?.getD false) (saved (w.drop 3))
def encoding (k d : Nat) (a : 0<d) : Encoding where
  left := ⟨List.ofFn (fun i : Fin d => current 24 (i.val+k)),by rw [List.length_ofFn];exact a⟩
  right := ⟨[false],by decide⟩
  start _ := origin k
  data w := List.ofFn (fun i : Fin (size k w) => body w (origin k+↑i.val))

theorem layout (r : Periodic k d) (a : 0<d) (w : List Bool) :
    (encoding k d a).row w=body w := by
  funext i
  rw [Encoding.row]
  by_cases lo : i<origin k
  · rw [if_pos (show i<(encoding k d a).start w from lo)]
    let j := (origin k-i-1).toNat
    have h : (encoding k d a).left.read ((encoding k d a).start w-i-1).toNat=
        current 24 (j+k) := by
      simp only [encoding,Period.read,List.get_eq_getElem,List.length_ofFn,List.getElem_ofFn]
      exact reduced r a j
    rw [h,body,seed,frame,show i= -↑(j+k) by unfold j;unfold origin at *;omega,Decade.west]
  rw [if_neg (show ¬i<(encoding k d a).start w from lo)]
  have l : ((encoding k d a).data w).length=size k w := List.length_ofFn
  have s : (encoding k d a).start w=origin k := rfl
  dsimp only
  split
  · simp only [encoding,List.get_eq_getElem,List.getElem_ofFn]
    rw [show origin k+↑(i-origin k).toNat=i by omega]
  next h =>
    rw [l,s] at h
    let j := (i-114).toNat
    have t : (w.drop 3).length+1≤j := by unfold j;unfold size origin at h;omega
    rw [body,show i=114+↑j by unfold j;unfold size origin at h;omega,
      suffix,saved,(Watched.terminated _).2 j t]
    exact (show ∀ j, (⟨[false],by decide⟩ : Period).read j=false by intro y;simp [Period.read]) _

theorem compiler : ∃ e : Encoding, ∀ (p q r : Bool) (w : List Bool),
    e.row (p::q::r::w)=seed p q r (saved w) ∧ Program (e.row (p::q::r::w)) p q r := by
  obtain ⟨k,d,a,_,y⟩ := periodic_input
  refine ⟨encoding k d a,?_⟩
  intro p q r w
  rw [layout y a]
  exact ⟨rfl,performs _ _ _ _⟩

end Rule30.Quick.Seven.Sampler
