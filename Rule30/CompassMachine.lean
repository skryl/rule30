import Rule30.CompassAlarm
import Rule30.WatchedEncoding

/-!
A simulation in the shared format. The translated padding and all
controller cells are independent of the finite input word.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Port.Wake
open Watched (pack pack_bit)

def done (s : Nat) := bitAt s=true

def simulation : Simulation next done alarm where
  Rel s x := Live x ∧ Packed x 0 s
  finish := by
    rintro s x ⟨h,p⟩ d
    exact ⟨953,fires.mpr ⟨h.phase 0,(physical h p).trans d⟩⟩
  advance := by
    rintro s x ⟨h,p⟩ e
    refine ⟨2634,by decide,⟨h.state 1,packed_step (h.prepend p) 2634⟩,?_⟩
    intro t lo a
    obtain ⟨y,r⟩ := fires.mp a
    obtain ⟨k,hk⟩ := (h.phase_iff _).mp y
    rw [show t=953 by omega] at r
    exact e ((physical h p).symm.trans r)

theorem halts (w : Nat) :
    Halts next done (startWord w) ↔ alarm.eventually (input w) :=
  simulation.correct (show simulation.Rel _ _ from And.intro (input_ok w) (input_pack w))

def encoding (k p : Nat) (hp : 0<p) : Encoding where
  left := ⟨List.ofFn (fun i : Fin p => wire (k+i.val)),by rw [List.length_ofFn];exact hp⟩
  right := ⟨[false],by decide⟩
  start _ := -↑k
  data w := List.ofFn fun i : Fin (k+202+w.length) => input (pack w) (-↑k+i.val)

private theorem wrap {k p : Nat} (hp : 0<p)
    (e : ∀ i≥k, wire (i+p)=wire i) (n : Nat) :
    wire (k+n)=wire (k+n%p) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases small : n<p
    · rw [Nat.mod_eq_of_lt small]
    let j := n-p
    have h : j+p=n := Nat.sub_add_cancel (by omega)
    have u := Nat.add_mod_right j p
    rw [h] at u
    rw [show k+n=k+j+p by omega,e _ (by omega),ih j (by omega),u]

theorem encoded (k p : Nat) (hp : 0<p) (e : ∀ i≥k, wire (i+p)=wire i)
    (w : List Bool) : (encoding k p hp).row w=input (pack w) := by
  funext i
  simp only [Encoding.row,encoding,List.length_ofFn]
  split
  · simp only [Period.read,List.get_eq_getElem,List.getElem_ofFn,List.length_ofFn]
    have u := (input_ok (pack w)).2 (-1-i).toNat
    rw [show (-1:Int)-↑(-1-i).toNat=i by omega] at u
    rw [←wrap hp e,u]
    congr 1
    omega
  split
  · simp only [List.get_eq_getElem,List.getElem_ofFn]
    congr 1
    omega
  rw [input,seed,if_neg (by omega),pack_bit,List.getElem?_eq_none (by omega)]
  simp [Period.read]

theorem has_encoding :
    ∃ k p : Nat, ∃ hp : 0<p, k+p≤controller.state.count ∧
      ∀ w, (encoding k p hp).row w=input (pack w) ∧
      (Halts next done (startWord (pack w)) ↔ alarm.eventually ((encoding k p hp).row w)) := by
  obtain ⟨k,p,hp,bd,e⟩ := controller.periodic
  refine ⟨k,p,hp,bd,fun w => ⟨encoded k p hp e w,?_⟩⟩
  rw [encoded k p hp e,halts]

end Rule30.Rotor.Front.Pair.Compass.Port.Wake
