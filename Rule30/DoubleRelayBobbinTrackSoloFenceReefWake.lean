import Rule30.DoubleRelayBobbinTrackSoloFenceReef
import Rule30.Cascade
import Rule30.Plan.Packed

/-! A bounded-window recurrence at speed −1/2 propagates any spatial collision to the entire western field. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
set_option Elab.async false

namespace Wake
open Plan.Packed (pack pack_bit pack_lt)
variable {x : Row} {d : Int} {a b : Int}

theorem cone (x : Row) (t : Nat) (a b : Int)
    (h : ∀i : Int,0≤i → i≤2*t → x (a+i)=x (b+i)) :
    run x t (a+t)=run x t (b+t) := by
  induction t generalizing a b with
  | zero => exact h 0 (by decide) (by decide)
  | succ t ih =>
    have m (j : Int) (l : 0≤j) (r : j≤2) :
        run x t (a+↑(t+1)-1+j) = run x t (b+↑(t+1)-1+j) := by
      rw [show a+↑(t+1)-1+j=a+j+↑t by omega,show b+↑(t+1)-1+j=b+j+↑t by omega]
      apply ih
      intro i e f
      rw [Int.add_assoc,Int.add_assoc]
      exact h _ (by omega) (by omega)
    have w := m 0 (by decide) (by decide)
    have g := m 1 (by decide) (by decide)
    have k := m 2 (by decide) (by decide)
    simp only [Int.add_zero,Int.sub_add_cancel] at w g
    rw [show a+↑(t+1)-1+2=a+↑(t+1)+1 by omega,show b+↑(t+1)-1+2=b+↑(t+1)+1 by omega] at k
    rw [run,step,step,w,g,k]

theorem recover (x : Row) (t : Nat) (a b : Int)
    (h : ∀i : Int,0<i → i≤2*t → x (a+i)=x (b+i))
    (e : run x t (a+t)=run x t (b+t)) : x a=x b := by
  induction t with
  | zero => simpa [run] using e
  | succ t ih =>
    have m (j : Int) (l : 0<j) (r : j≤2) :
        run x t (a+j+↑t) = run x t (b+j+↑t) := by
      apply cone
      intro i u v
      rw [Int.add_assoc,Int.add_assoc]
      exact h _ (by omega) (by omega)
    have g := m 1 (by decide) (by decide)
    have k := m 2 (by decide) (by decide)
    rw [show a+1+↑t=a+↑(t+1) by omega,show b+1+↑t=b+↑(t+1) by omega] at g
    rw [show a+2+↑t=a+↑(t+1)+1 by omega,show b+2+↑t=b+↑(t+1)+1 by omega] at k
    rw [run,step,step,localRule,localRule,g,k,Bool.xor_left_inj,
        show a+↑(t+1)-1=a+↑t by omega,show b+↑(t+1)-1=b+↑t by omega] at e
    exact ih (fun i l u => h i l (by omega)) e

/-- Rightwards equality of the next 12p cells and repetition of
the six-tick flight at delay p imply equality one farther west. -/
theorem prior {p : Nat} (l : 0<p)
    (h : ∀i : Int,0<i → i≤12*p → x (a+i)=x (b+i))
    (ea : run x (6*p) (a+6*p)=x (a+9*p))
    (eb : run x (6*p) (b+6*p)=x (b+9*p)) : x a=x b := by
  apply recover x (6*p) a b (fun i r s => h i r (by omega))
  rw [show a+↑(6*p)=a+6*↑p by omega,show b+↑(6*p)=b+6*↑p by omega,ea,eb]
  exact h _ (by omega) (by omega)

theorem back {p : Nat} (l : 0<p)
    (h : ∀i : Int,0<i → i≤12*p → x (a+i)=x (b+i))
    (ea : ∀j≤a,run x (6*p) (j+6*p)=x (j+9*p))
    (eb : ∀j≤b,run x (6*p) (j+6*p)=x (j+9*p)) :
    ∀k : Nat,x (a-k)=x (b-k) := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    apply prior l _ (ea _ (by omega)) (eb _ (by omega))
    intro i r s
    by_cases e : i≤k
    · rw [show a-↑k+i=a-↑(↑k-i).toNat by omega, show b-↑k+i=b-↑(↑k-i).toNat by omega]
      exact ih _ (by omega)
    rw [show a-↑k+i=a+(i-↑k) by omega,show b-↑k+i=b+(i-↑k) by omega]
    exact h _ (by omega) (by omega)

/-- A repeated spatial block behind the first defect is impossible if
the period relation is valid back down to that defect. -/
theorem conflict (f : Front x d true) {i j : Nat} (lt : i<j)
    (e : ∀k : Nat,x (d+↑i-k)=x (d+↑j-k)) : False := by
  let δ : Int := ↑j-↑i
  have pos : 0<δ := by unfold δ;omega
  have h (u : Nat) : x (d+1-↑u*δ)=false := by
    induction u with
    | zero => simpa using f.cap.2.1
    | succ u ih =>
      have g : 0≤(u:Int)*δ := Int.mul_nonneg (by omega) (by omega)
      have c := e ((j:Int)-1+↑u*δ).toNat
      rw [show d+↑j-↑((j:Int)-1+↑u*δ).toNat=d+1-↑u*δ by omega,
          show d+↑i-↑((j:Int)-1+↑u*δ).toNat=d+1-↑(u+1)*δ by
            rw [Int.natCast_succ,Int.add_mul,Int.one_mul]
            unfold δ at *
            omega] at c
      exact c.trans ih
  have m := h 15
  rw [f.west _ (by omega),cycle (j:=1) (by omega)] at m
  contradiction

def width (p : Nat) := 2^(12*p)+9*p+1


theorem retain (f : Front x d true) (p : Nat) :
    Front (run x (6*p)) (d-3*p) true := by
  induction p with
  | zero => simpa [run] using f
  | succ p ih =>
    have y := ih.move
    rw [←run_add,show 6*p+6=6*(p+1) by omega,show d-3*↑p-3=d-3*↑(p+1) by omega] at y
    exact y

theorem separate (f : Front x d true) (p : Nat) (l : 0<p) :
    ∃j : Nat,j<width p ∧ run x (6*p) (d-3*p+j)≠x (d+j) := by
  apply Classical.byContradiction
  intro no
  have z := retain f p
  have w (r : Int) (t : r≤d+↑(2^(12*p):Nat)) :
      run x (6*p) (r+6*p)=x (r+9*p) := by
    by_cases e : r+9*p<d
    · rw [z.west _ (by omega),f.west _ e]
      congr 1
      omega
    have m : run x (6*p) (d-3*p+↑(r+9*p-d).toNat)=x (d+↑(r+9*p-d).toNat) :=
      Classical.byContradiction fun ne => no ⟨_,by unfold width;omega,ne⟩
    rw [show d-3*↑p+↑(r+9*p-d).toNat=r+6*p by omega,show d+↑(r+9*p-d).toNat=r+9*p by omega] at m
    exact m
  let bits (i k : Nat) := x (d+↑i+↑k+1)
  obtain ⟨i,j,a,b,c⟩ := Cascade.duplicate (2^(12*p)) (fun k => pack (bits k) (12*p))
    (fun k => pack_lt _ _)
  apply conflict f a
  apply back l _ (fun r e => w r (by omega)) (fun r e => w r (by omega))
  intro k r u
  have q := congrArg (fun v : Nat => v.testBit (k-1).toNat) c
  simp only [pack_bit,decide_eq_true (show (k-1).toNat<12*p by omega),Bool.true_and,bits] at q
  rw [show d+↑i+↑(k-1).toNat+1=d+↑i+k by omega,
      show d+↑j+↑(k-1).toNat+1=d+↑j+k by omega] at q
  exact q

def rail (x : Row) (d : Int) (n j : Nat) := run x (6*n) (d-3*n+j)
def block (x : Row) (d : Int) (N n : Nat) := pack (rail x d n) (width N)

theorem different (f : Front x d true) (n p : Nat) (l : 0<p) :
    ∃j : Nat,j<width p ∧ rail x d (n+p) j≠rail x d n j := by
  obtain ⟨j,v,m⟩ := separate (retain f n) p l
  rw [←run_add,show 6*n+6*p=6*(n+p) by omega,
      show d-3*↑n-3*↑p+↑j=d-3*↑(n+p)+↑j by omega] at m
  exact ⟨j,v,m⟩

/-- Every N+1 consecutive snapshots are pairwise different. The
aperture depends on the requested separation, never on the epoch. -/
theorem distinct (f : Front x d true) {n m N : Nat} (l : n<m) (v : m≤n+N) :
    block x d N n ≠ block x d N m := by
  have b : width (m-n) ≤ width N := by
    have h := Nat.pow_le_pow_right (by decide : 0<2)
      (show 12*(m-n)≤12*N by omega)
    unfold width
    omega
  obtain ⟨j,h,o⟩ := different f n (m-n) (by omega)
  rw [show n+(m-n)=m by omega] at o
  intro e
  have u := congrArg (fun v : Nat => v.testBit j) e.symm
  simp only [block,pack_bit,decide_eq_true (show j<width N by omega),Bool.true_and] at u
  exact o u

end Wake

end Rule30.DoubleRelay.Bobbin.Track.Solo.Fence.Reef
