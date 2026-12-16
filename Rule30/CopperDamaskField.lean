import Rule30.CopperDamaskCollect

/-! Fixed address grid with two lanes per output bit. Query masks revisit the appropriate prefix and then return the register to the live carry. -/
namespace Rule30.Copper.Damask
open ForwardLoom.Switch
open Rule30.Copper.Weft (board padded tick place date count scriptSize)
open ForwardLoom.Toggle (atSite)
open Rotor.Front.Pair.Compass.Queue.Flare (site bit same)
open Rule30.Copper.Weft (Script)
open Rule30.Copper.Skein (pin)
open Twill (delta Lens display restore early last running cell gate acc)
set_option Elab.async false

abbrev Port := Bool × Nat × Nat

def ports (n m : Nat) : List Port :=
  [false,true].flatMap fun b => (List.range n).flatMap fun i =>
    (List.range m).map fun j => (b,i,j)

def stride (n : Nat) := 2*n+6
def lead (n : Nat) := 4*n+2
def startOf (n r : Nat) := lead n+stride n*r+(2+n)

theorem present {b : Bool} {i j n m : Nat} (u : i<n) (v : j<m) : (b,i,j)∈ports n m :=
  List.mem_flatMap.mpr ⟨b,by cases b <;> simp,List.mem_flatMap.mpr
    ⟨i,List.mem_range.mpr u,List.mem_map.mpr ⟨j,List.mem_range.mpr v,rfl⟩⟩⟩

theorem splitAt {α : Type} [BEq α] [LawfulBEq α] {w : List α} {x : α} (h : x∈w) :
    ∃u v,w=u++x::v ∧ u.length=w.idxOf x := by
  induction w with
  | nil => simp at h
  | cons y w ih =>
    by_cases e : y=x
    · subst y;exact ⟨[],w,rfl,by simp⟩
    obtain ⟨u,v,d,t⟩ := ih (by simpa [Ne.symm e] using h)
    refine ⟨y::u,v,by rw [List.cons_append,d],?_⟩
    rw [List.length_cons,t,List.idxOf_cons,beq_eq_false_iff_ne.mpr e];rfl

theorem silent (n : Nat) : acc id (List.replicate n false)=false := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ,Twill.consAcc,ih];rfl

theorem sameAcc {α : Type} (g : α → Bool) (w : List α) :
    acc id (w.map g)=acc g w := by
  induction w with
  | nil => rfl
  | cons x u ih => rw [List.map_cons,Twill.consAcc,Twill.consAcc,ih];rfl

variable {α : Type} (k : Kit α)

def feed (w : List α) (i : Nat) :=
  ((w.take (i+1)).map k.flag)++List.replicate (w.length-(i+1)) false

def ask (w : List α) (b : Bool) (i j : Nat) : Lens :=
  fun a => (w[i]?.map (fun x => k.bit x b j a)).getD false

def one (w : List α) (p : Port) :=
  query p.1 (ask k w p.1 p.2.1 p.2.2) (feed k w p.2.1)

def put (w : List α) (v : List Port) := v.flatMap (one k w)
def script (w : List α) := head k w++put k w (ports w.length k.n)
def width (n : Nat) := lead n+stride n*(ports n k.n).length

theorem feedSize (w : List α) (i : Nat) : (feed k w i).length=w.length := by
  rw [feed,List.length_append,List.length_map,List.length_take,List.length_replicate];omega

theorem fed (w : List α) (i : Nat) :
    acc id (feed k w i)=acc k.flag (w.take (i+1)) := by
  rw [feed,Twill.accJoin,silent,Bool.xor_false,sameAcc]

theorem oneSize (w : List α) (p : Port) : (one k w p).length=stride w.length := by
  rw [one,querySize,feedSize];rfl

theorem putSize (w : List α) (v : List Port) : (put k w v).length=stride w.length*v.length := by
  induction v with
  | nil => simp [put]
  | cons p v ih =>
    rw [put,List.flatMap_cons,List.length_append,←put,oneSize,ih,List.length_cons,
      Nat.mul_succ,Nat.add_comm]

theorem neutral (w : List α) (v : List Port) (s : State) : (put k w v).foldl applyTo s=s := by
  induction v with
  | nil => rfl
  | cons p v ih =>
    rw [put,List.flatMap_cons,List.foldl_append,one,restoreAll];exact ih

theorem size (w : List α) : (script k w).length=width k w.length := by
  rw [script,List.length_append,headSize,putSize];rfl

end Rule30.Copper.Damask
