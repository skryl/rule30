import Rule30.Commands

/-!
A programmable prefix before a periodic stream of commands.
The synchronization test bounds the width needed to synthesize each
extra pair. The initial row always agrees with the same background on
the left, in the same spatial phase. The right exterior is blank.
-/
namespace Rule30.Commands
open Carrier

structure Stream where
  base : Row
  width : Nat
  period : Nat
  positive : 0 < width
  phase : 0 < period
  spatial : ∀ k : Nat, base (-↑(width+k)) = base (-↑k)
  cycle : ray base period = base
  sync : ∀ (s : Fin period) (a b : Bool),
    back (fun k => ray base s.val (-↑k)) (a,b) width =
      back (fun k => ray base s.val (-↑k)) (false,false) width

namespace Stream
variable (c : Stream)

def edge (t k : Nat) := ray c.base t (-↑k)

theorem shift (t k : Nat) : c.edge t (c.width+k) = c.edge t k := by
  induction t generalizing k with
  | zero => simpa [edge,ray,run] using c.spatial k
  | succ t ih =>
    have a (j : Nat) :
        c.edge (t+1) j = localRule (c.edge t (j+2)) (c.edge t (j+1)) (c.edge t j) := by
      unfold edge
      rw [advance]
      congr 2 <;> omega
    rw [a,a,Nat.add_assoc,Nat.add_assoc,ih,ih,ih]

theorem shifted (t n k : Nat) : c.edge t (c.width*n+k) = c.edge t k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_comm (c.width*n), Nat.add_assoc, shift, ih]

theorem reduce (t : Nat) : ray c.base t = ray c.base (t%c.period) := by
  have h (q s : Nat) : ray c.base (c.period*q+s) = ray c.base s := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [Nat.mul_succ, Nat.add_comm (c.period*q), Nat.add_assoc, Carrier.add, c.cycle, ih]
  have eq := h (t/c.period) (t%c.period)
  rw [Nat.div_add_mod] at eq
  exact eq

theorem synchronizes (t : Nat) (u v : Op) (m : Nat) (hm : c.width ≤ m) :
    back (c.edge t) u m = back (c.edge t) v m := by
  induction hm with
  | refl =>
    have e : c.edge t = c.edge (t%c.period) := by funext k; unfold edge; rw [reduce]
    rw [e]
    let s : Fin c.period := ⟨t%c.period, Nat.mod_lt _ c.phase⟩
    exact (c.sync s u.1 u.2).trans (c.sync s v.1 v.2).symm
  | step _ ih => rw [back,back,ih]

def Tail (x : Row) (n t : Nat) :=
  ∀ k : Nat, c.width*n ≤ k → x (-↑k) = c.edge t k

theorem restore {x : Row} {n t : Nat}
    (h : c.Tail (ray x 1) n (t+1)) : c.Tail x (n+1) t := by
  intro k hk
  let b := c.width*n
  have left (i : Nat) : ray x 1 (-↑(b+i)) = c.edge (t+1) i :=
    (h _ (Nat.le_add_right _ _)).trans (c.shifted _ _ _)
  have right (i : Nat) : ray (ray c.base t) 1 (-↑(b+i)) = c.edge (t+1) i := by
    rw [← Carrier.add]
    exact c.shifted _ _ _
  rw [Nat.mul_succ] at hk
  have ge : b+c.width ≤ k := hk
  have e := (back_at x b _ left (k-b)).trans
    ((c.synchronizes _ _ _ _ (by omega)).trans (back_at _ b _ right (k-b)).symm)
  rw [Nat.add_sub_of_le (show b ≤ k by omega)] at e
  exact congrArg Prod.snd e

def program : List Op → Nat → Row
  | [], t => ray c.base t
  | q::qs, t => undo q (program qs (t+1))

theorem tail (qs : List Op) (t : Nat) : c.Tail (c.program qs t) qs.length t := by
  induction qs generalizing t with
  | nil => intro k _; rfl
  | cons q qs ih =>
    rw [List.length_cons,program]
    apply c.restore
    intro k hk
    exact (advance_undo q _ _ (by omega)).trans (ih (t+1) k hk)

def emit (qs : List Op) (t n : Nat) :=
  qs.foldr layer (List.ofFn fun i : Fin n => c.edge ((t+qs.length)%c.period) i.val)

theorem emit_eq (qs : List Op) (t n : Nat) :
    c.emit qs t n = List.ofFn fun i : Fin n => c.program qs t (-↑i.val) := by
  induction qs generalizing t with
  | nil => simp only [emit,List.foldr_nil,List.length_nil,Nat.add_zero,program,edge,← c.reduce t]
  | cons q qs ih =>
    rw [show c.emit (q::qs) t n = layer q (c.emit qs (t+1) n) by
      simp only [emit,List.foldr_cons,List.length_cons,
        show t+(qs.length+1) = t+1+qs.length by omega]]
    rw [ih, layer_ok q (fun i => c.program qs (t+1) (-↑i)) n]
    simp [program,undo]


def encoding (ops : List Bool → List Op) : Encoding where
  start w := 1 - ↑(c.width*(ops w).length)
  data w := (c.emit (ops w) 0 (c.width*(ops w).length)).reverse
  left := ⟨List.ofFn fun k : Fin c.width => c.base (-↑k.val), by simpa using c.positive⟩
  right := ⟨[false], by decide⟩

variable (ops : List Bool → List Op)

theorem size (w : List Bool) :
    ((c.encoding ops).data w).length = c.width * (ops w).length := by
  simp [encoding,emit_eq]

private theorem mod_edge (k : Nat) : c.base (-↑(k%c.width)) = c.base (-↑k) := by
  have a := c.shifted 0 (k/c.width) (k%c.width)
  rw [Nat.div_add_mod] at a
  simpa [edge,ray,run] using a.symm

theorem left (w : List Bool) :
    Agree 0 ((c.encoding ops).row w) (c.program (ops w) 0) := by
  intro j hj
  simp only [Encoding.row,encoding,emit_eq,List.length_reverse,List.length_ofFn,
    List.get_eq_getElem]
  let b := c.width*(ops w).length
  split
  · rename_i lo
    let i := (1 - (b : Int) - j - 1).toNat
    have ij : -↑(b+i) = j := by unfold i b; omega
    have e := c.tail (ops w) 0 (b+i) (Nat.le_add_right _ _)
    rw [ij,c.shifted] at e
    rw [e]
    simp only [Period.read,List.length_ofFn,List.get_eq_getElem,List.getElem_ofFn]
    simpa only [edge,ray,run,Int.ofNat_zero,Int.sub_zero] using c.mod_edge i
  · rw [dif_pos (by omega),List.getElem_reverse,List.getElem_ofFn]
    simp only [List.length_ofFn]
    congr 1
    omega

theorem right (w : List Bool) (i : Int) (hi : 0 < i) :
    (c.encoding ops).row w i = false := by
  simp only [Encoding.row,encoding,emit_eq,List.length_reverse,List.length_ofFn]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp [Period.read]

def label (t : Nat) := pair (ray c.base t) 0

theorem load {x : Row} {s : Nat} (qs : List Op)
    (h : Agree 0 x (c.program qs s)) (t : Nat) :
    pair (ray x t) 0 = qs[t]?.getD (c.label (s+t)) := by
  induction qs generalizing x s t with
  | nil =>
    rw [program] at h
    simp only [label,pair,List.getElem?_nil,Option.getD_none,Carrier.add]
    rw [h.after t _ (by decide),h.after t _ (by decide)]
  | cons q qs ih =>
    rw [program] at h
    cases t with
    | zero =>
      have e : pair x 0 = q := by
        rw [show pair x 0 = pair (undo q (c.program qs (s+1))) 0 by
          unfold pair;rw [h _ (by decide),h _ (by decide)],prepared,back]
      simpa [ray,run,pair] using e
    | succ t =>
      have next : Agree 0 (ray x 1) (c.program qs (s+1)) :=
        fun j hj => (h.after 1 j hj).trans (advance_undo q _ j hj)
      rw [show t+1=1+t by omega,Carrier.add,ih next,
        show s+1+t=s+(1+t) by omega,show 1+t=t+1 by omega]
      rfl

theorem plays (w : List Bool) (t : Nat) :
    pair (ray ((c.encoding ops).row w) t) 0 = (ops w)[t]?.getD (c.label t) := by
  simpa using c.load _ (c.left ops w) t

end Stream
end Rule30.Commands
