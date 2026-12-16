import Rule30.QueueVetoCarryLaunch

/-! At every generated address there was an earlier write. Its
mask was read on the same ray that later supplies the head.
The ray's first changed strobe precedes both readings. -/
namespace Rule30.QueueVeto.Carry
open Rotor.Front.Pair.Compass.Queue (Panel Fast.Clock)
open Rotor.Front.Pair.Compass.Queue.Flare
open TrackChime
open HiddenTile.Ivy.Fifo (Word line)
open Ruler (frame)
set_option Elab.async false
set_option maxRecDepth 14000
set_option maxHeartbeats 2300000
open Penta.Veil (due base period rank issue readAt)

theorem assigned (p : CTS.Program) (w : Word) (live : ∀n,line p w n≠[])
    (j : Nat) (l : w.length≤j) :
    ∃n i d u,line p w n=d::u ∧ i<(issue p n d).length ∧ j=n+(d::u).length+i := by
  have find (t : Nat) (e : j<t+(line p w t).length) :
      ∃n i d u,line p w n=d::u ∧ i<(issue p n d).length ∧ j=n+(d::u).length+i := by
    induction t with
    | zero =>
      change j<0+w.length at e
      omega
    | succ n ih =>
      by_cases a : j<n+(line p w n).length
      · exact ih a
      obtain ⟨d,u,v⟩ := List.exists_cons_of_ne_nil (live n)
      rw [v,List.length_cons] at a
      rw [Penta.Veil.update p w n d u v,List.length_append] at e
      refine ⟨n,j-(n+(d::u).length),d,u,v,?_,?_⟩ <;> rw [List.length_cons] <;> omega
  exact find j (by have := List.length_pos_iff.mpr (live j);omega)

theorem earlier (m e L i : Nat) (l : m≤e) (h : i<L) :
    2^(rank (e+i))<due m e L := by
  have v := Penta.Veil.due_eq m e L l (by omega)
  have a : 8^m≤8^(e+i) := Nat.pow_le_pow_right (by decide) (by omega)
  have b : 8^(e+i)≤8^(e+L-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have c := Penta.Veil.lengths m
  rw [period,base] at v
  rw [Penta.Veil.scale]
  omega

namespace Reader
variable (p : CTS.Program) (c : Fast.Clock) (w : Word)

theorem history (keys : Loaded c w) (flags : Flags c w.length)
    (live : ∀n,line p w n≠[]) (j : Nat) (l : w.length≤j) :
    let u := walk p c (w.length+j)
    ∃n i v a,
      write p c (walk p c (w.length+n))=v ∧ j=n+(line p w n).length+i ∧
      a=due w.length (n+(line p w n).length) v.length ∧
      n<j ∧ i<v.length ∧ readAt (walk p c (w.length+n))<a ∧
      2^(rank j)<a ∧ a<u ∧ u<readAt u ∧
      c.row a (c.tap (rank j))=mask c w.length j ∧
      c.row (readAt u) (c.tap (rank j))=v.getD i false := by
  obtain ⟨n,i,d,t,h,b,rfl⟩ := assigned p w live j l
  have z := stored p c w keys n i d t h b
  have v := (schedule p c w keys n (Penta.Veil.earlier_live p w n (live n))).1.1
  rw [h] at v
  dsimp only
  refine ⟨n,i,issue p n d,due w.length (n+(d::t).length) (issue p n d).length,?_⟩
  rw [(runs p c w keys flags n (live n)).1,
    (runs p c w keys flags _ (live _)).1,h,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem b]
  exact ⟨z.1,rfl,rfl,by rw [List.length_cons];omega,b,z.2.1,
    earlier _ _ _ _ v b,z.2.2⟩

theorem tapsReady (keys : Loaded c w) (flags : Flags c w.length)
    (live : ∀n,line p w n≠[]) (j : Nat) (l : w.length≤j) :
    ∃a,2^(rank j)<a ∧ a<walk p c (w.length+j) ∧
      c.row a (c.tap (rank j))=mask c w.length j := by
  obtain ⟨_,_,_,a,_,_,_,_,_,_,e,b,_,u,_⟩ := history p c w keys flags live j l
  exact ⟨a,e,b,u⟩

end Reader

end Rule30.QueueVeto.Carry
