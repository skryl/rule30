import Rule30.CompassBellCrestRelayResolve

/-!
The passive relation is single-valued. A live physical row determines
the input and elapsed time, and a command row determines one full
source configuration. Unbounded position information can be used
to establish this relation. It is absent from the alarm.
-/
namespace Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
open Pulse (Word)
open Queue.Flare
open Queue.Flare.Relay (program target atStep)

variable {x : Row} {w v : Word} {t u : Nat}

theorem atSlot (w : Word) (k : Nat) (h : k≤size w) :
    board w (anchor (size w+k)+12)=(data w k).1 ∧
    board w (anchor (size w+k)+13)=(data w k).2 := by
  have p := interval (size w)
  have q := interval (size w+k)
  have eq (j : Int) (l : 12≤j) (e : j≤13) :
      board w (anchor (size w+k)+j)=field (data w k).1 (data w k).2 j := by
    rw [board,if_pos (by omega),patternAt,
      show (anchor (size w+k)+j-anchor (size w)).toNat/143=k by omega,
      show anchor (size w+k)+j-anchor (size w+k)=j by omega]
  exact ⟨eq _ (by decide) (by decide),eq _ (by decide) (by decide)⟩

private theorem allData (s : size w=size v) (h : board w=board v) (k : Nat) (l : k≤size w) :
    data w k=data v k := by
  have a := atSlot w k l
  rw [h,s] at a
  have b := atSlot v k (by omega)
  exact Prod.ext (a.1.symm.trans b.1) (a.2.symm.trans b.2)

private theorem tail (b : Bool) (q : Word) (c : Bool) (j : Nat)
    (h : j<(q++[c]).length) :
    (data (tape b q c) (j+1)).2=(q++[c])[j] := by
  have f := copied b q c (j+1)
  dsimp only at f
  have u : (data (tape b q c) (j+1)).1=false := by simp [data]
  rw [u,Bool.false_or,Bool.not_eq_true',Fault,List.getElem?_eq_getElem h,Option.some.injEq] at f
  exact (show ∀ a b : Bool, (a=false ↔ b=false) → a=b by decide) _ _ f

theorem original (a : Form w) (b : Form v) (e : size w=size v) (h : board w=board v) : w=v := by
  obtain ⟨p,y,c,rfl⟩ := a
  obtain ⟨q,z,d,rfl⟩ := b
  have f := allData e h
  have g : p=q := congrArg Prod.fst (f 0 (Nat.zero_le _))
  have r : y.length=z.length := by rw [scale,scale] at e;omega
  have t : y++[c]=z++[d] := by
    refine List.ext_getElem (by simp [r]) ?_
    intro i l u
    rw [←tail p y c i l,←tail q z d i u,
        f _ (by rw [scale];simp only [List.length_append,List.length_singleton] at l;omega)]
  have i := List.append_inj_left t r
  have j := List.append_inj_right t r
  rw [g,i,show c=d by simpa using j]

theorem uniqueRow (a : Live w t) (b : Live v u) (h : run (board w) t=run (board v) u) :
    w=v ∧ t=u := by
  have q := resolved a b h
  exact ⟨original a.1 b.1 q.1 q.2.2,q.2.1⟩

theorem current (a : Form w) (e : Before w t) : Live w (stamp t) := by
  refine ⟨a,fun j l => ?_⟩
  have q := clearUntil a e j l
  rwa [literal,encoded] at q

theorem uniqueCommand (a : Form w) (e : Before w t) (b : Form v) (f : Before v u)
    (h : scene w t=scene v u) : w=v ∧ t=u := by
  rw [scene,scene,encoded,encoded] at h
  obtain ⟨q,g⟩ := uniqueRow (current a e) (current b f) h
  refine ⟨q,?_⟩
  rcases Nat.lt_trichotomy t u with l|l|l
  · exact False.elim ((Nat.ne_of_lt (ordered l)) g)
  · exact l
  exact False.elim ((Nat.ne_of_lt (ordered l)) g.symm)

theorem functional {s r : CTS.Config program} (a : sim.Rel s x) (b : sim.Rel r x) : s=r := by
  obtain ⟨w,t,e,h,rfl,u⟩ := a
  obtain ⟨v,j,f,g,rfl,p⟩ := b
  obtain ⟨rfl,rfl⟩ := uniqueCommand e h f g (u.symm.trans p)
  rfl

end Rule30.Rotor.Front.Pair.Compass.Bell.Crest.Scan.Relay
