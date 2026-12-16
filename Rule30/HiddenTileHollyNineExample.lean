import Rule30.HiddenTileHollyNinePeriod

/-! Encode two independent ternary digits in one fixed window. One short
periodic instruction sequence rereads the oldest digit, shifts and writes
the sum modulo three. The source program supplies no data at run time. -/
namespace Rule30.HiddenTile.Holly.Home.Nine

def opcode : Nat → Op
  | 1 => ⟨false,[0],[0,0,0,0],by decide⟩
  | 2 => ⟨false,[0,0],[0,0,0],by decide⟩
  | 3 => ⟨false,[0,0,0],[0,0],by decide⟩
  | 4 => ⟨false,[0,0,0,0],[0],by decide⟩
  | 5 => ⟨false,[0,0,0,0,0],[],by decide⟩
  | 6 => ⟨false,[],[1],by decide⟩
  | 7 => ⟨false,[1],[],by decide⟩
  | 8 => ⟨true,[],[0,0,0,0],by decide⟩
  | _ => ⟨false,[],[0,0,0,0,0],by decide⟩

def exec : List Nat → Phase → Phase
  | [],i => i
  | a::as,i => exec as (effect (opcode a) i)

abbrev Trit := Fin 3

def join (a b : Trit) : Phase := ⟨3*a.val+b.val,by omega⟩
def add (a b : Trit) : Trit := ⟨(a.val+b.val)%3,Nat.mod_lt _ (by decide)⟩

def fib := [4,1,2,4,0,3,1]
def program : Feed := fun j => opcode fib[j%7]!
def step (p : Trit × Trit) := (p.2,add p.1 p.2)
def tritPair : (Trit × Trit) → Nat → (Trit × Trit)
  | p,0 => p
  | p,n+1 => step (tritPair p n)

set_option maxHeartbeats 4000000
set_option maxRecDepth 3500

theorem updates (a b : Trit) :
    exec [0,1,2,3,4,5] (join a b)=join (add a 1) b ∧
    exec [2,1,0,3,3,2,0,1] (join a b)=join a (add b 1) ∧
    exec fib (join a b)=join b (add a b) := by decide +revert +kernel

theorem periodSeven : Repeats program 0 7 := by
  refine ⟨by decide,fun i _ => ?_⟩
  rw [program,program,Nat.add_mod_right]

theorem runBlock (n : Nat) (i : Phase) :
    state program (7*n) i 7=exec fib i := by
  have e (k : Nat) : program (7*n+k)=program k := by
    rw [program,program,Nat.add_comm,Nat.add_mul_mod_self_left]
  rw [state,state,state,state,state,state,state,state,e,e,e,e,e,e,e]
  rfl

theorem shift {x : Row} {a b : Trit} (g : Aligned x program 0 (join a b)) (n : Nat) :
    let p := tritPair (a,b) n
    Aligned (run x (86009*n)) program (7*n) (join p.1 p.2) := by
  induction n with
  | zero => exact g
  | succ n ih =>
    have h := ih.after 7
    rw [runBlock,(updates _ _).2.2,orbit,←run_add] at h
    rw [Nat.mul_succ,Nat.mul_succ]
    exact h

theorem trits :
    ∃e : Encoding,∀a b : Trit,∀n : Nat,∀c d : Trit,
      shows (run (e.row (List.replicate (join a b).val false)) (86009*n)) (join c d) ↔
        (c,d)=tritPair (a,b) n := by
  obtain ⟨u,v,l,_,e⟩ := recurring periodSeven
  refine ⟨install program u v l,?_⟩
  intro a b n c d
  have g := e (List.replicate (join a b).val false)
  rw [reads] at g
  rw [observed (shift g n)]
  exact (show ∀a b c d : Trit,join c d=join a b ↔ (c,d)=(a,b) by decide) _ _ _ _

end Rule30.HiddenTile.Holly.Home.Nine
