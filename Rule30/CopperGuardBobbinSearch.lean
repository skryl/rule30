import Rule30.CopperGuardBobbinPace

/-!
A total computable calibration. The (very large) search inspects
a single bare moving clock at numeric offsets and never simulates
the received source word. Only the input length enters the search.
-/
namespace Rule30.Copper.GuardBobbin
open Rotor.Front.Pair.Compass
open HiddenTile.Ivy.Fifo (Word line tick takeOne)
open ForwardLoom.Bobbin (source X Y Logic.bit)
open ForwardLoom.Bobbin.Fifo
open Queue.Flare.Focus.Path (state live)
open Queue.Binary (age body)

def candidates (m h : Nat) : List Trial := (List.range h).flatMap fun a =>
  (List.range (Q^h)).flatMap fun p =>
    (List.range (cycle (rank m h))).map fun t => ⟨a,p,t⟩

def test (m h : Nat) (v : Trial) :=
  decide (v.a<h ∧ v.p%4=1 ∧ v.t<cycle (rank m h)) &&
    paint m h v 0 && (List.range (limit m)).all fun i => !paint m h v (i+1)

theorem sound (m h : Nat) (v : Trial) : test m h v=true ↔ valid m h v := by
  simp only [test,valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_range,Bool.not_eq_true']
  constructor
  · rintro ⟨⟨⟨a,b,c⟩,d⟩,e⟩
    refine ⟨a,b,c,d,?_⟩
    intro i u f
    simpa only [Nat.sub_add_cancel u] using e (i-1) (by omega)
  rintro ⟨a,b,c,d,e⟩
  exact ⟨⟨⟨a,b,c⟩,d⟩,fun i u => e (i+1) (by omega) u⟩

def seek (m h : Nat) := (candidates m h).find? (test m h)

theorem existsSetting (m : Nat) : ∃ h, (seek m h).isSome=true := by
  obtain ⟨h,v,l,e⟩ := possible m
  have a : v∈candidates m h :=
    List.mem_flatMap.mpr ⟨v.a,List.mem_range.mpr e.1,
      List.mem_flatMap.mpr ⟨v.p,List.mem_range.mpr l,
        List.mem_map.mpr ⟨v.t,List.mem_range.mpr e.2.2.1,rfl⟩⟩⟩
  refine ⟨h,?_⟩
  cases g : seek m h with
  | some _ => rfl
  | none =>
    exact False.elim ((List.find?_eq_none.mp g v a) ((sound m h v).mpr e))

def search (m : Nat) :=
  Queue.Mask.search (fun h => (seek m h).isSome) 0 (existsSetting m) (by omega)

def padding (m : Nat) := (search m).val
def plan (m : Nat) := (seek m (padding m)).get (search m).property

theorem accepted (m : Nat) : valid m (padding m) (plan m) := by
  have g : seek m (padding m)=some (plan m) := (Option.some_get (search m).property).symm
  exact (sound m _ _).mp (List.find?_some g)

def front (m : Nat) := leading m (plan m)
def tail (m : Nat) := padding m-(plan m).a+4*m+2
def N (m : Nat) := n m (padding m)
def code (w : Word) := input (front w.length) (tail w.length) w
def S (m : Nat) := K (N m)

theorem length (m : Nat) : span (front m) (tail m) m=N m := by
  have := (accepted m).1
  unfold span front leading tail N n
  omega

theorem delay (m : Nat) : m+1≤front m ∧ 10*m+8≤N m := by
  unfold front leading N n
  omega

theorem computed (w : Word) :
    age 0 (code w)=origin (N w.length)+Q^front w.length*inc w := by
  rw [code,changed,length]

theorem exact (w : Word) : stops (code w) ↔ true∉w := stop _ _ w

theorem timing (w : Word) (i : Nat) :
    line source (code w) i=[] ↔ true∉w ∧ finish (N w.length)≤i := by
  rw [code,exhausted,length]

theorem ready (w : Word) (i : Nat) :
    live source (code w) i ↔ true∈w ∨ i≤finish (N w.length) := by
  rw [code,active,length]

end Rule30.Copper.GuardBobbin
