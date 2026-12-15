import Rule30.TagRelayGate
import Rule30.HiddenTileHollySix

/-! A generated guarded bit steers the second live tag step.
A single-site edit at the guard interface reverses the append
decision. The spatial and temporal detectors are those of Holly. -/
namespace Rule30.TagRelay

open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Queue (tape)
open HiddenTile.Holly.Home.Queue.Six (program fitsAll)
open HiddenTile.Ivy.Fifo (line)
open Recurrent (toggle)

/-- This one six-rule program serves all the variants below. -/
def feed := Queue.feed program
def source (q : Bool) (k : Nat) := line program (tape (select q)) k
def stop (u : Nat) (q : Bool) (t : Nat) :=
  q=true ∧ ∃k : Nat,3≤k ∧ t=u+anchor k
def lost (u : Nat) (q : Bool) (t : Nat) :=
  q=true ∧ ∃k : Nat,3≤k ∧ t=u+mark k
def heard (r : Nat → Row) (t : Nat) :=
  ∀j,j<18080 → r (t+j) sensor=beat 0 j

def intervene (x : Row) (d : Nat) (t : Nat) : Row :=
  if t<d then run x t else run (toggle (run x d) 53) (t-d)

structure Track (r : Nat → Row) (u : Nat) (q : Bool) : Prop where
  start : Queue.Loaded (r u) program (tape (select q))
  next : ∀t,r (u+t)=run (r u) t
  quiet : ∀t,t<u → ¬detector.fires (r t)

variable {x : Row} {q : Bool} {r : Nat → Row} {u d k t : Nat}

theorem exhausted (q : Bool) (k : Nat) : source q k=[] ↔ q=true ∧ 3≤k := by
  rw [source,Queue.Six.empty]
  cases q
  · rw [Queue.Six.ended,show Queue.Six.stop (select false)=none by rfl]
    simp
  rw [Queue.Six.ended,show Queue.Six.stop (select true)=some 3 by rfl]
  simp

private theorem early (g : Queue.Loaded (r u) program (tape (select q)))
    (p : ∀t,r (u+t)=run (r u) t) (l : u≤16780) (b : t<u) : ¬heard r t := by
  have a : Aligned (r u) feed 0 (select q) := by
    rw [Queue.Loaded,Queue.tape.round] at g
    exact g
  intro h
  let v := u+965-t
  have e : t+v=u+anchor 0 := by unfold v anchor;omega
  apply conflict (label (select q)) (d:=v) (by unfold v;omega)
  · intro i
    rw [←h _ (by unfold v;omega),←Nat.add_assoc,e,Nat.add_assoc,p]
    exact a.hears 0 (327+i.val) (by omega)
  intro _
  rw [←h _ (by unfold v;omega),show t+(v-63)=u+(period*0+902) by unfold v;omega,p]
  exact a.blank 0

theorem Track.continuous (g : Queue.Loaded (run x u) program (tape (select q)))
    (l : u≤16780) : Track (run x) u q := by
  refine ⟨g,run_add x u,fun t b h => ?_⟩
  exact early (r:=run x) g (run_add x u) l b (confirmed h)

theorem reached (h : Socket (run x d) feed q) :
    Queue.Loaded (run x (d+91)) program (tape (select q)) := by
  rw [run_add,Queue.Loaded,Queue.tape.round]
  exact h.launch

theorem natural (h : Socket (run x d) feed q) (l : d≤16689) :
    Track (run x) (d+91) q := Track.continuous (reached h) (by omega)

theorem single (x : Row) (d : Nat) (j : Int) :
    intervene x d d j≠run x d j ↔ j=53 := by
  rw [intervene,if_neg (by omega),Nat.sub_self,run,Recurrent.toggle_one]

theorem changed (h : Socket (run x d) feed q) (l : d≤16689) :
    Track (intervene x d) (d+91) (!q) := by
  have z : Queue.Loaded (run (toggle (run x d) 53) 91) program (tape (select (!q))) := by
    rw [Queue.Loaded,Queue.tape.round]
    exact h.flip.launch
  have e (v : Nat) : intervene x d (d+v)=run (toggle (run x d) 53) v := by
    rw [intervene,if_neg (by omega),Nat.add_sub_cancel_left]
  constructor
  · rwa [e]
  · intro t
    rw [Nat.add_assoc,e,e,run_add]
  intro t u
  by_cases a : t<d
  · rw [intervene,if_pos a]
    exact (natural h l).quiet t u
  obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt a)
  rw [e]
  exact (Track.continuous z (by decide)).quiet v (by omega)

theorem Track.raw (h : Track r u q) (k : Nat) :
    r (u+period*k) 4=(!((source q k).head?.getD false)) ∧
    r (u+period*k) 6=(source q k)[1]?.getD false ∧
    r (u+period*k) 7=(source q k)[2]?.getD false := by
  rw [h.next]
  exact h.start.raw (fitsAll _) k

/-- The later raw site chooses the amount appended, including zero. -/
theorem Track.append (h : Track r u q) :
    r u 4=false ∧ r u 6=(!q) ∧ r u 7=true ∧
    r (u+69537) 4=q ∧
    source q 2=[true]++(if r (u+69537) 4 then [] else [false,true]) ∧
    r (u+139074) 6=false ∧ r (u+139074) 7=(!q) := by
  have a := h.raw 0
  have b := (h.raw 1).1
  have c := (h.raw 2).2
  rw [Nat.mul_zero,Nat.add_zero] at a
  change r (u+69537) 4=_ at b
  change r (u+139074) 6=_ ∧ r (u+139074) 7=_ at c
  rw [a.1,a.2.1,a.2.2,b,c.1,c.2]
  cases q <;> decide

theorem Track.spatial (h : Track r u q) (t : Nat) : detector.fires (r t) ↔ stop u q t := by
  by_cases l : t<u
  · refine ⟨fun a => False.elim (h.quiet t l a),?_⟩
    rintro ⟨_,k,_,e⟩;omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
  rw [h.next,h.start.spatial (fitsAll _)]
  constructor
  · rintro ⟨k,a,b⟩
    have z := (exhausted _ _).mp b
    exact ⟨z.1,k,z.2,by omega⟩
  rintro ⟨g,k,b,e⟩
  exact ⟨k,by omega,(exhausted _ _).mpr ⟨g,b⟩⟩

theorem Track.vertical (h : Track r u q) (l : u≤16780) (t : Nat) :
    heard r t ↔ stop u q t := by
  by_cases b : t<u
  · refine ⟨fun g => False.elim (early h.start h.next l b g),?_⟩
    rintro ⟨_,k,_,e⟩;omega
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  have e : heard r (u+s) ↔ found (r u) s := by
    simp only [heard,found,Nat.add_assoc,h.next]
  rw [e,←h.spatial,h.next,h.start.vertical (fitsAll _),h.start.spatial (fitsAll _)]

theorem Track.column (h : Track r u q) (s : Nat) :
    r (u+s) sensor≠rhythm feed s ↔ lost u q (u+s) := by
  rw [h.next,feed,h.start.seen (fitsAll _),←show source q (s/period)=
    line program (tape (select q)) (s/period) from rfl,
    exhausted]
  constructor
  · rintro ⟨a,b,c⟩
    exact ⟨b,s/period,c,by unfold mark period at *;omega⟩
  rintro ⟨b,k,c,e⟩
  unfold mark period at *
  exact ⟨by omega,b,by omega⟩

end Rule30.TagRelay
