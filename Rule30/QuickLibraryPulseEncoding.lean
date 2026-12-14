import Rule30.QuickLibraryPulseCycle
import Rule30.WatchedEncoding

/-!
Literal finite input with fixed periodic tails for each eventually
periodic script. The three-command cycle therefore uses one common
left period for all inputs.
-/
namespace Rule30.Quick.Seven.Library.Pulse
open Watched (pack pack_bit)

def patch (p : Program) (a : Nat) :=
  List.ofFn (fun i : Fin a => tape p 0 (a-1-i.val))

def code (p : Program) (a b : Nat) (pos : 0<b) : Encoding where
  left := ⟨List.ofFn (fun i : Fin b => tape p 0 (a+i.val)),by rw [List.length_ofFn];exact pos⟩
  right := ⟨[false],by decide⟩
  start _ := -↑a
  data u := patch p a ++ u

variable {p : Program} {a b : Nat}

private theorem cycle (pos : 0<b) (repeatable : ∀ j≥a,tape p 0 (j+b)=tape p 0 j)
    (k : Nat) : tape p 0 (a+(k%b))=tape p 0 (a+k) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases lt : k<b
    · rw [Nat.mod_eq_of_lt lt]
    rw [Nat.mod_eq_sub_mod (by omega),ih (k-b) (by omega),
      ←repeatable (a+(k-b)) (by omega),show a+(k-b)+b=a+k by omega]

theorem encoded (pos : 0<b) (repeatable : ∀ j≥a,tape p 0 (j+b)=tape p 0 j)
    (u : List Bool) : (code p a b pos).row u=start p (pack u) := by
  funext i
  rw [Encoding.row,start,seed]
  by_cases lt : i< -(a:Int)
  · rw [if_pos (show i<(code p a b pos).start u from lt),if_pos (by omega)]
    simp only [code,Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    rw [cycle pos repeatable,show a+(-↑a-i-1).toNat=(-1-i).toNat by omega]
  rw [if_neg (show ¬i<(code p a b pos).start u from lt)]
  have len : (patch p a).length=a := List.length_ofFn
  change (if h : (i- -↑a).toNat<(patch p a++u).length then
      (patch p a++u).get ⟨_,h⟩ else
      (code p a b pos).right.read ((i- -↑a).toNat-(patch p a++u).length))=_
  by_cases neg : i<0
  · have hk : (i- -↑a).toNat<(patch p a).length := by omega
    rw [if_pos neg,dif_pos (by rw [List.length_append];omega),List.get_eq_getElem,
      List.getElem_append_left hk]
    simp only [patch,List.getElem_ofFn,show a-1-(i- -↑a).toNat=(-1-i).toNat by omega]
  rw [if_neg neg,pack_bit]
  by_cases small : i.toNat<u.length
  · rw [dif_pos (by rw [List.length_append];omega),List.get_eq_getElem,
      List.getElem_append_right (show (patch p a).length≤(i- -↑a).toNat by omega),List.getElem?_eq_getElem small]
    simp only [Option.getD_some]
    congr 1
    omega
  rw [dif_neg (by rw [List.length_append];omega),List.getElem?_eq_none (by omega)]
  simp [code,Period.read]

theorem Cyclic.encoding {i m : Nat} (h : Cyclic p i m) (pos : 0<m) :
    ∃ a b : Nat, ∃ hb : 0<b, a+b≤11*(i+m)+2^(22*(i+m)) ∧
      ∀ u, (code p a b hb).row u=start p (pack u) := by
  obtain ⟨a,b,l,t,e⟩ := h.exterior pos
  exact ⟨a,b,l,t,encoded l e⟩

theorem Cycle.encoding :
    ∃ e : Encoding, ∀ u, e.row u=start Cycle.program (pack u) ∧
      (Halts Cycle.turn Cycle.hit (pack u) ↔ alarm.eventually (e.row u)) := by
  obtain ⟨a,b,hb,_,ok⟩ := Cycle.periodic.encoding (by decide)
  exact ⟨code Cycle.program a b hb,fun u => ⟨ok u,by rw [ok,Cycle.correct]⟩⟩

end Rule30.Quick.Seven.Library.Pulse
