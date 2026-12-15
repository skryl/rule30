import Rule30.DoubleTapePentRewriteRead

/-!
A live return and a preloaded digit traverse an arbitrarily long
blank interval in opposite directions. Both speeds are exactly one.
The update takes place when the gap has length one.
-/
namespace Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
open Routing
set_option Elab.async false

def spacer (k : Nat) : Op := ⟨k,2*k,0,k⟩
def offset (x : Row) (i : Nat) : Row := fun j => x (j-↑i)
def wait (x : Row) (i : Nat) := offset (run x i) i

theorem safe_gap (k : Nat) : (spacer k).Safe := by
  refine ⟨Nat.le_refl _,Nat.le_refl _,fun _ _ => ?_⟩
  rw [Op.guard]
  generalize Packet.evolve _ _ = x
  generalize Packet.evolve _ _ = y
  rw [show (spacer k).reach=0 from Nat.sub_self _]
  simp [Rule30.Packet.agree,Rule30.Plan.Packed.ones]

variable {x y : Row} {k t : Nat} {q d : Bool}

private theorem empty (x : Row) (n : Nat) (j : Int)
    (e : ∀ i, j-↑n≤i → i≤j+↑n → x i=false) : run x n j=false := by
  refine Eq.trans (light_cone (y:=fun _ => false) e) ?_
  clear e
  induction n generalizing j with
  | zero => rfl
  | succ n ih => rw [run,Rule30.step,ih,ih,ih];rfl

theorem east (x : Row) (n : Nat) (j : Int)
    (e : ∀ i, j<i → i≤j+2*n → x i=false) : run x n (j+n)=x j := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [run,Rule30.step,localRule,show j+↑(n+1:Nat)-1=j+n by omega,ih (by
      exact fun i a b => e i a (by omega)),
      empty x n _ (fun i a b => e i (by omega) (by omega)),
      empty x n _ (fun i a b => e i (by omega) (by omega))]
    simp

theorem west (m : Signal x q) (e : ∀ i : Int, -2-2*k≤i → i< -2 → x i=false) :
    Signal (wait x k) q := by
  induction k with
  | zero => simpa [wait,offset,run] using m
  | succ k ih =>
    have a := ih (fun i lo hi => e i (by omega) hi)
    have b : run x k (-2-↑k)=q := a.1
    have c : run x k (-1-↑k)=true := a.2
    have f : run x k (-4-↑k)=false :=
      empty x k _ (fun i lo hi => e i (by omega) (by omega))
    have g : run x k (-3-↑k)=false :=
      empty x k _ (fun i lo hi => e i (by omega) (by omega))
    constructor
    · rw [wait,offset,run,Rule30.step,show -2-↑(k+1:Nat)-1= -4-↑k by omega,
        show -2-↑(k+1:Nat)+1= -2-↑k by omega,show -2-↑(k+1:Nat)= -3-↑k by omega,
        b,f,g,localRule,Bool.false_or,Bool.false_xor]
    rw [wait,offset,run,Rule30.step,show -1-↑(k+1:Nat)-1= -3-↑k by omega,
      show -1-↑(k+1:Nat)+1= -1-↑k by omega,show -1-↑(k+1:Nat)= -2-↑k by omega,
      b,c,g,localRule,Bool.or_true];rfl

theorem clear_gap (l : Down x ((spacer k).load y)) (i : Int) (lo : -2-2*k≤i) (hi : i< -2) :
    x i=false := by
  have a := (Op.readied (safe_gap k) l).1 (i+2+2*k).toNat (by change _<2*k;omega)
  change (0:Nat).testBit _=x (-↑(2*k:Nat)+↑(i+2+2*k).toNat+ -2) at a
  rw [Nat.zero_testBit,show -↑(2*k:Nat)+↑(i+2+2*k).toNat+ -2=i by omega] at a
  exact a.symm

theorem far (l : Down x ((spacer k).load y)) : Down (wait x k) y := by
  have a := (Op.readied (safe_gap k) l).2
  intro i hi
  have r := a i hi
  change run (fun j => x (j-2)) k (i+↑k-↑(2*k:Nat))=y i at r
  rw [Recurrent.translate,show i+↑k-↑(2*k:Nat)-2=i+ -2-↑k by omega] at r
  exact r

theorem reach (l : Down x ((spacer k).load y)) (m : Signal x q) :
    Signal (wait x k) q := west m (clear_gap l)

theorem gap (l : Down x ((spacer k).load (load d y))) :
    ∀ i : Int, -4-2*k<i → i< -2 → x i=false := by
  intro i lo hi
  by_cases g : -2-2*k≤i
  · exact clear_gap l i g hi
  have e := east x k i (fun j a b => clear_gap l j (by omega) (by omega))
  rw [show i+↑k= -3-↑k by omega] at e
  exact e.symm.trans (pair (far l)).1

theorem digit (l : Down x ((spacer k).load (load d y))) : x (-4-2*k)=d := by
  have e := east x k (-4-2*k) (fun j a b => gap l j a (by omega))
  rw [show -4-2*(k:Int)+↑k= -4-↑k by omega] at e
  exact e.symm.trans (pair (far l)).2

theorem converge (l : Down x ((spacer k).load (load d y))) (m : Signal x q) (h : t≤k) :
    run x t (-4-2*k+t)=d ∧ Signal (wait x t) q ∧
      ∀ i : Int, -4-2*k+t<i → i< -2-t → run x t i=false :=
  ⟨(east x t _ (fun i lo hi => gap l i lo (by omega))).trans (digit l),
    west m (fun i lo hi => gap l i (by omega) hi),
    fun i lo hi => empty x t i (fun j a b => gap l j (by omega) (by omega))⟩

end Rule30.Rotor.Front.Pair.Compass.DoubleTape.Pent.Rewrite
