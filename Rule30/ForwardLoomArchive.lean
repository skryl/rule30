import Rule30.ForwardLoomChain

/-!
Every nontrivial production has a definite later reader for every one
of its letters. That reader obtains the unchanged data pulse at the
original offset across all intervening passes, then commits its bit.
-/
namespace Rule30.ForwardLoom
open Rotor.Front.Pair.Compass
open CTS (Program Config)
open Pulse (Word)
open Queue (launch)
open ForwardWave (station period flags arrive install Begin)
open ForwardWeave (Post)

namespace Relay

variable {p : Program} {w u : Word} {r v : Relay p w} {q : Config p} {i n k : Nat}

theorem Active.later (g : Active n r) (a : Active k v) (e : n<k) :
    r.post.time 1<v.post.time 1 ∧ r.post.rank<v.post.rank := by
  induction a with
  | first => omega
  | @next u v k b x ih =>
    have t : u.post.time 1<v.post.time 1 := by
      rw [x.carrier.contact]
      exact v.post.ordered (by decide)
    by_cases y : n=k
    · subst k
      obtain rfl := g.unique b
      exact ⟨t,x.carrier.deeper⟩
    obtain ⟨z,l⟩ := ih (by omega)
    exact ⟨Nat.lt_trans z t,Nat.lt_trans l x.carrier.deeper⟩

theorem Active.written (g : Active n r) (h : r.Reads n u q) (a : Active k v)
    (d : n≤k) :
    ∃ t, v.x=train (u++t) k := by
  induction a with
  | first a =>
    obtain rfl := (show n=0 by omega)
    obtain rfl := g.unique (.first a)
    exact ⟨[],by rw [List.append_nil];exact h.data⟩
  | @next b v j m e ih =>
    by_cases z : n=j+1
    · subst n
      obtain rfl := g.unique (.next m e)
      exact ⟨[],by rw [List.append_nil];exact h.data⟩
    obtain ⟨t,l⟩ := ih (by omega)
    exact ⟨t++b.production,by rw [e.timing,output,l,append,rotate,List.append_assoc]⟩

theorem Active.lasts (g : Active n r) (h : r.Reads n u q) (a : Active k v)
    (d : n≤k) (l : i<u.length) : v.x.data i=r.x.data i := by
  obtain ⟨t,e⟩ := g.written h a d
  rw [e,h.data]
  simp [train,List.getElem?_append_left l]

/-- The initial tape and every old appendant occupy nonoverlapping
time slots. A received letter becomes the only bit of choice for
the corresponding production. -/
theorem Active.reader (g : Active n r) (h : r.Reads n u q)
    (l : n≤i) (e : i<u.length) (a : Active i v) :
    v.b=r.x.data i ∧
    (∀ k (z : Relay p w), n≤k → k≤i → Active k z → z.x.data i=r.x.data i) := by
  obtain ⟨t,y⟩ := g.written h a l
  have z := v.sampled
  rw [y,select,List.getElem?_append_left e] at z
  exact ⟨by rw [h.data];exact z.symm,fun _ _ d _ f => g.lasts h f d e⟩

theorem Active.birth (g : Active n r) (h : r.Reads n u q)
    (e : i<r.production.length) :
    ∃ v : Relay p w, Active (u.length+i) v ∧
      v.b=(r.production[i]?).getD false ∧
      (∀ j (z : Relay p w), n<j → j≤u.length+i → Active j z →
        z.x.data (u.length+i)=(r.production[i]?).getD false) := by
  have a : n<u.length := by
    by_cases y : n<u.length
    · exact y
    have z : q.tape=[] := h.rest.symm.trans (List.drop_eq_nil_of_le (by omega))
    simp [production,h.head,z] at e
  obtain ⟨d,c⟩ := h.sends
  obtain ⟨v,f⟩ := active p w (u.length+i)
  obtain ⟨k,b⟩ := (Active.next g c).reader (c.step h) (by omega)
    (by rw [List.length_append];omega) f
  have x := (c.step h).data
  rw [x] at k b
  simp only [train,List.getElem?_append_right (by omega : u.length≤u.length+i),
    Nat.add_sub_cancel_left] at k b
  exact ⟨v,f,k,b⟩

/-- Arrival at that offset is necessary for recording a one. Complementing
only the received data pulse at the selected tick (a diagnostic, not a
Rule 30 edit) changes the committed bit. -/
def invert (x : Burst) (i : Nat) : Burst :=
  {x with data := fun k => if i=k then !(x.data k) else x.data k}

theorem Reads.flip (h : r.Reads n u q) :
    ∀ b, Select (invert r.x n) b ↔ b=(!r.b) := by
  intro b
  have x := r.sampled
  rw [h.data,select] at x
  simp [Select,invert,h.data,train,pulse,x,eq_comm]

end Relay

end Rule30.ForwardLoom
