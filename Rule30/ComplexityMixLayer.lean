import Rule30.ComplexityMixRepeat
import Rule30.ComplexityWalk

/-!
Each vertex has b lanes. A layer sends the parity of a masked
subset of incoming lanes to each output lane. Masks are shared
across destinations. Pausing at any vertex is permitted.
-/
namespace Rule30.Complexity.Uniform.Mix
set_option maxHeartbeats 4000000
set_option maxRecDepth 7800
set_option Elab.async false
variable {α β γ : Type} {n b : Nat}

open Reach (Path Walk Within)
abbrev Arc (n : Nat) := Fin n × Fin n
abbrev Graph (n : Nat) := Arc n → Bool
abbrev Node (n b : Nat) := Fin (n*b)
abbrev Vector (n b : Nat) := Node n b → Bool
abbrev Bank (n b : Nat) := Fin b → Vector n b
abbrev Trial (n b : Nat) := Nat → Bank n b

def pack (x : Fin n) (i : Fin b) : Node n b :=
  ⟨i.val+x.val*b,by
    have l := Nat.mul_le_mul_right b x.isLt
    rw [Nat.succ_mul] at l
    omega⟩

theorem enough (j : Node n b) : 0<b := by
  by_cases e : b=0
  · have h : 0<n*b := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
    rw [e,Nat.mul_zero] at h;omega
  omega

def home (j : Node n b) : Fin n := ⟨j.val/b,(Nat.div_lt_iff_lt_mul (enough j)).mpr j.isLt⟩
def lane (j : Node n b) : Fin b := ⟨j.val%b,Nat.mod_lt _ (enough j)⟩

theorem home_pack (x : Fin n) (i : Fin b) : home (pack x i)=x := by
  apply Fin.ext
  change (i.val+x.val*b)/b=x.val
  rw [Nat.add_mul_div_right i.val x.val (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt),Nat.div_eq_of_lt i.isLt,Nat.zero_add]

theorem lane_pack (x : Fin n) (i : Fin b) : lane (pack x i)=i := by
  apply Fin.ext
  change (i.val+x.val*b)%b=i.val
  rw [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt i.isLt]

def allowed (g : Graph n) (x z : Fin n) := decide (x=z) || g (x,z)

def incoming (g : Graph n) (u : Vector n b) (z : Fin n) : Vector n b :=
  fun i => u i && allowed g (home i) z

def spread (g : Graph n) (m : Bank n b) (u : Vector n b) : Vector n b :=
  fun j=>dot (List.finRange (n*b)) (incoming g u (home j)) (m (lane j))

def lit (u : Vector n b) (x : Fin n) := any (fun i : Fin b=>u (pack x i))

def seed (s : Node n b) : Vector n b := fun j=>decide (j=s)

def wave (g : Graph n) (m : Trial n b) (s : Node n b) : Nat → Vector n b
  | 0 => seed s
  | t+1 => spread g (m t) (wave g m s t)

theorem earlier (g : Graph n) (m m' : Trial n b) (s : Node n b) (t : Nat)
    (e : ∀k<t,m k=m' k) : wave g m s t=wave g m' s t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [wave,wave,e t (by omega),ih (fun k l=>e k (by omega))]

theorem protect (g : α → Graph n) (u : α → Vector n b) (x z : α → Fin n)
    (l : List α) (h : ∀a∈l,lit (u a) (x a)=true ∧ allowed (g a) (x a) (z a)=true) :
    ∃m : Bank n b,2^b*(miss l (fun a=>lit (spread (g a) m (u a)) (z a))).length ≤ l.length := by
  obtain ⟨m,w⟩ := masks (fun a=>incoming (g a) (u a) (z a)) b l (by
    intro a e
    obtain ⟨i,d⟩ := (exists_iff _).mp (h a e).1
    refine ⟨pack (x a) i,?_⟩
    change u a (pack (x a) i)=true at d
    simp only [incoming,d,home_pack,(h a e).2,Bool.and_true])
  refine ⟨m,?_⟩
  simpa only [lit,spread,home_pack,lane_pack] using w

theorem padding {g : Graph n} {x z : Fin n} {l : List (Fin n)}
    (w : Walk g x l z) : ∃v : Nat → Fin n,v 0=x ∧ (∀t,l.length≤t → v t=z) ∧
    ∀t,allowed g (v t) (v (t+1))=true := by
  induction l generalizing x with
  | nil => exact ⟨fun _=>z,(show x=z from w).symm,fun _ _=>rfl,fun _=>by simp [allowed]⟩
  | cons y l ih =>
    rw [Walk] at w
    obtain ⟨v,r,h,p⟩ := ih w.2
    refine ⟨fun t=>match t with | 0=>x | k+1=>v k,rfl,?_,?_⟩
    · rintro (_|t) i
      · simp at i
      exact h t (by simpa using i)
    rintro (_|t)
    · change allowed g x (v 0)=true
      simp [r,allowed,w.1]
    exact p t

end Rule30.Complexity.Uniform.Mix
