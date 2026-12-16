import Rule30.BobbinGuardWalk

/-! During a single wait with queue length growth at least three,
the parser accepts every tape up to the previous length at explicit
distinct times. The phase is determined by the tape length. -/
namespace Rule30.ForwardLoom.Bobbin.Guard
open Rotor.Front.Pair.Compass
open Pulse (Word)
open CTS (Program Config initial)
open Queue.Fast (Clock shape raw)
open Queue.Binary (State Move Loaded age parse capacity elapsed)
open Queue.Flare.Focus.Path (state live)
set_option Elab.async false

def rank (j L : Nat) (v : Word) := j+L+2-v.length
def start (c : Clock) (j L : Nat) (v : Word) := age (rank j L v) v-c.E

variable {c : Clock} {p : Program} {j L k : Nat} {v x y w : Word}

theorem bracket (j : Nat) (w : Word) :
    2^(j+w.length+1)<age j w ∧ age j w≤2^(j+w.length)*5 := by
  obtain ⟨u,r⟩ := Queue.Binary.bounds w
  have := Nat.two_pow_pos w.length
  rw [Nat.pow_succ] at r
  rw [Nat.add_assoc,Nat.pow_add,age,Nat.pow_add 2 j w.length, Nat.mul_assoc]
  exact ⟨Nat.mul_lt_mul_of_pos_left (by rw [Nat.pow_succ];omega) (Nat.two_pow_pos _),
         Nat.mul_le_mul_left _ (by omega)⟩

theorem between (j : Nat) (z : x.length+3≤y.length) (l : v.length≤x.length) :
    age j x<age (rank j x.length v) v ∧
      age (rank j x.length v) v<age (j+1) y := by
  obtain ⟨a,b⟩ := bracket (rank j x.length v) v
  have f := (bracket j x).2
  have g := (bracket (j+1) y).1
  have p : rank j x.length v+v.length=j+x.length+2 := by unfold rank;omega
  rw [p,Nat.add_assoc,Nat.pow_add 2 (j+x.length),show (2^(2+1):Nat)=8 from rfl] at a
  rw [p,Nat.pow_add 2 (j+x.length),show (2^2:Nat)=4 from rfl] at b
  have u := Nat.pow_le_pow_right (by decide : 0<2)
    (show j+x.length+5≤j+1+y.length+1 by omega)
  rw [Nat.pow_add 2 (j+x.length),show (2^5:Nat)=32 from rfl] at u
  omega

def Insert (c : Clock) (p : Program) (w : Word) (j k n : Nat) (v : Word) :=
  elapsed p w j<n ∧ n<elapsed p w (j+1) ∧
  c.E+n=age k v ∧ v.length≤capacity c (raw p).length k

theorem inserted (e : c.E=age 0 w) (h : live p w (j+1))
    (z : (state p w j).tape.length+3≤(state p w (j+1)).tape.length)
    (l : v.length≤(state p w j).tape.length) :
    let L := (state p w j).tape.length
    Insert c p w j (rank j L v) (start c j L v) v := by
  have b : live p w j := fun _ u => h _ (Nat.lt_succ_of_lt u)
  obtain ⟨_,a,u⟩ := Queue.Binary.reaches e b
  have g := (Queue.Binary.reaches e h).2.1
  obtain ⟨d,f⟩ := between j z l
  dsimp only [Insert,start]
  refine ⟨by omega,by omega,by omega,Nat.le_trans l (Nat.le_trans u ?_)⟩
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold rank;omega)) _

variable {n m : Nat}

theorem parsed {n : Nat} (a : Insert c p w j k n v) :
    ∀ i u,parse c (raw p).length (c.row n) i u=true ↔ k=i ∧ u=v :=
  Queue.Binary.parsed c a.2.2.1 a.2.2.2

theorem distinct {l : Nat} (a : Insert c p w j k n v) (b : Insert c p w j l n y) :
    k=l ∧ y=v := (parsed a _ _).mp ((parsed b _ _).mpr ⟨rfl,rfl⟩)

theorem excluded (t : Loaded c p) (e : c.E=age 0 w) (h : live p w (j+1))
    (a : Insert c p w j k n v) (g : live p w m) : n≠elapsed p w m := by
  obtain ⟨l,d,_⟩ := a
  rcases Nat.lt_trichotomy m j with u|rfl|u
  · have b : live p w j := fun _ r => h _ (Nat.lt_succ_of_lt r)
    have := Queue.Binary.earlier t e b u
    omega
  · omega
  by_cases b : m=j+1
  · rw [b];omega
  have := Queue.Binary.earlier t e g (show j+1<m by omega)
  omega

theorem restart (a : Insert c p w j k n v) (h : k%p.size=0) :
    State c (initial p v) n :=
  initialState h a.2.2.1 a.2.2.2

end Rule30.ForwardLoom.Bobbin.Guard
