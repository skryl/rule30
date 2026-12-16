import Rule30.CopperGuardHarborPort

/-! The six observed bits choose a return or a deviation after
1, 5, 7 or 8 ticks. Each finite mask admits both possible fresh
eastern cells on every tick. No trailing bit is prescribed. -/
namespace Rule30.Copper.GuardHarbor
open Coupler.Beat (Pair FirstPair)
open Center.Reverse (word short)
open Center (word_bit)
open Center.Masks (pre pre_step)
open Quick.Decade (ground packed clock)
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option Elab.async false

variable {x : Row} {a : Int} {d p t s : Nat}

open Quick.Decade (row round)
namespace Port
variable {y : Row} {v k i : Nat}


def data (x : Row) := word x 48 6

def lag (v : Nat) :=
  if v%2=1 then 1 else
  if v ∈ [8,16,24,40,48,56] then 5 else
  if v ∈ [14,22,30,46,54,62] then 7 else
  if v ∈ [2,6,10,26,38,42,58] then 21 else 8

def hold (x : Row) := lag (data x)=21
def Matches (x : Row) (t : Nat) := ∀i≤t,Slot (run x i) i

def need (i v : Nat) := request i ^^ decide (lag v=i+1)
def tag (b : Bool) : Nat := if b then 0xaaaaaaaaaaaaaaaa else 0x5555555555555555
def back : Nat → Nat → Nat → Nat
  | _,0,s => s
  | p,d+1,s => pre 6 (guide p) (back (p+1) d s)

theorem ranges (v : Nat) : lag v=1 ∨ lag v=5 ∨ lag v=7 ∨ lag v=8 ∨ lag v=21 := by
  unfold lag
  repeat' first | omega | split

theorem continueIff (x : Row) : hold x ↔ data x ∈ [2,6,10,26,38,42,58] :=
  (show ∀v : Fin 64,lag v.val=21 ↔ v.val ∈ [2,6,10,26,38,42,58] by decide +kernel)
    ⟨data x,short x 48 6⟩

private theorem table : ∀v : Fin 64,∀i : Fin 20,i.val<lag v.val → guide i.val=false →
    (back 0 i.val (tag (need i.val v.val))).testBit v.val=true := by decide +kernel

theorem transfer (h : ∀i<d,run x i 47=guide (p+i))
    (e : (back p d s).testBit (data x)=true) :
    s.testBit (data (run x d))=true := by
  induction d generalizing p x with
  | zero => exact e
  | succ d ih =>
    have b : ∀i<d,run (step x) i 47=guide (p+1+i) := by
      intro t l
      rw [show p+1+t=p+(t+1) by omega,
        show run (step x) t=run x (t+1) by rw [Nat.add_comm t 1,run_add];rfl]
      exact h _ (by omega)
    rw [back,←(show x 47=guide p by simpa using h 0 (by omega))] at e
    rw [Nat.add_comm d 1,run_add]
    exact ih b (pre_step x 47 6 _ e)

theorem Matches.sample (h : Matches x t) (l : t<20) (w : t<lag (data x))
    (e : guide t=false) : run x t 48=need t (data x) := by
  have a : ∀j<t,run x j 47=guide (0+j) := by
    intro j u
    rw [Nat.zero_add]
    exact (h _ (by omega)).read (by omega)
  have b := transfer a (table ⟨data x,short x 48 6⟩ ⟨t,l⟩ w e)
  have r : ∀z : Fin 64,∀v : Bool,(tag v).testBit z.val=true → z.val.testBit 0=v := by
    decide +kernel
  have y := r ⟨data (run x t),short _ 48 6⟩ _ b
  simpa only [data,word_bit _ _ (by decide : 0<6),Int.natCast_zero,Int.add_zero] using y

theorem Ready.before (h : Ready x) (l : t≤20) (r : t<lag (data x)) : Matches x t := by
  induction t with
  | zero =>
    intro j e
    rw [show j=0 by omega]
    exact h
  | succ t ih =>
    have m := ih (by omega) (by omega)
    intro j e
    by_cases b : j≤t
    · exact m _ b
    rw [show j=t+1 by omega,run]
    apply (m t (by omega)).next l
    intro q
    rw [m.sample l (by omega) q,need,decide_eq_false (by omega),Bool.xor_false]

theorem Ready.back (h : Ready x) (v : hold x) : Ready (run x 20) :=
  (h.before (by decide : 20≤20) (by unfold hold at v;omega) 20 (by decide)).home

theorem Ready.lose (h : Ready x) (v : ¬hold x) :
    run x (lag (data x)) 47≠guide (lag (data x)) := by
  unfold hold at v
  have r := ranges (data x)
  let i := lag (data x)-1
  have l : i<20 := by unfold i;omega
  have u : lag (data x)=i+1 := by unfold i;omega
  have q : guide i=false := by
    have z : i=0 ∨ i=4 ∨ i=6 ∨ i=7 := by omega
    rcases z with e|e|e|e <;> rw [e] <;> decide
  have m := h.before (t:=i) (by omega) (by omega)
  rw [u,run]
  apply (m i (by omega)).drop l q
  rw [m.sample l (by omega) q,need,decide_eq_true u,Bool.xor_true]


end Port

end Rule30.Copper.GuardHarbor
