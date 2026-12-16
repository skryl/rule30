import Rule30.HiddenTileHollyFourEdit

/-! Initial placement puts the discharge at the same absolute
coordinates for every selected word. The Holly alarm consequently
needs no moving reference frame. -/
namespace Rule30.HiddenTile.Holly.Home.Four
open Recurrent (frame)
open Fir (view view_run)
open Hub (replace)

def quiet : Tally.Program := fun _ => false
def input (v : Nibble) (n : Nat) := drive n (encode v) (Tally.deck quiet 0)
def Ready (x : Row) (n : Nat) (u v : Nibble) :=
  Store (view x (distance n)) (input v n) (encode u)
def initRow (n : Nat) (u v : Nibble) :=
  fun j => loadAt (encode u) (input v n) (j-distance n)
def alter (x : Row) (n : Nat) := replace x (distance n+21) (!x (distance n+21))

variable {x : Row} {n t : Nat} {u v : Nibble}

theorem startRow (n : Nat) (u v : Nibble) : Ready (initRow n u v) n u v := by
  unfold Ready
  have r : view (initRow n u v) (distance n)=loadAt (encode u) (input v n) := by
    funext i;rw [view,initRow,show distance n+i-distance n=i by omega]
  rw [r];exact loaded _ _

theorem Ready.result (g : Ready x n u v) :
    Tally.Ready (run x (duration n)) quiet 0 (answer u v) := by
  have a := discharge (n:=n) (j:=encode v) (y:=Tally.deck quiet 0) g
  have e : frame (view x (distance n)) (16*n+21)=run x (duration n) := by
    funext i;rw [frame,view_run,view,duration,distance];congr 1 <;> omega
  have h : answer (encode u) (encode v)=answer u v := by
    have r : encode u=encode v ↔ u=v := by
      constructor
      · intro a;rw [←encoded u,←encoded v,a]
      exact fun z => congrArg encode z
    simp only [answer,r]
  rw [e,h] at a
  exact a

theorem Ready.change (g : Ready x (n+1) u v) :
    Ready (run (alter x (n+1)) 208) n (if u=1 then 2 else u) v := by
  have a := changed (n:=n) (j:=encode v) (y:=Tally.deck quiet 0) g
  have r : switch (view x (distance (n+1)))=view (alter x (n+1)) (distance (n+1)) := by
    funext j
    simp only [view,switch,alter,replace,
      show distance (n+1)+j=distance (n+1)+21 ↔ j=21 by omega]
  have e (w : Row) :
      frame (view w (distance (n+1))) 16=view (run w 208) (distance n) := by
    funext j;rw [frame,view_run,view,view,distance,distance];congr 1 <;> omega
  rw [r,e,updated] at a
  exact a

theorem still (i : Value) (k : Nat) : state (Tally.maps quiet) 0 i k=i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [state,ih]
    exact (by decide : ∀i : Value,Tally.next false i=i) _

theorem Ready.after (g : Ready x n u v) (t : Nat) :
    found x (duration n+t) ↔ u=v ∧ ∃k,t=anchor k := by
  have e : found x (duration n+t) ↔ found (run x (duration n)) t := by
    simp only [found,Nat.add_assoc,run_add]
  rw [e,g.result.vertical]
  by_cases a : u=v <;> simp [still,answer,a]

theorem Ready.pre (g : Ready x n u v) (l : n≤79) (a : t<duration n) (h : found x t) : False := by
  let d := duration n+965-t
  have e : t+d=duration n+965 := by unfold d;omega
  have b : d≤17745 := by unfold d duration;omega
  apply conflict (label (answer u v)) (d:=d) (by omega)
  · intro j
    rw [←h _ (by omega),←Nat.add_assoc,e,Nat.add_assoc,run_add]
    exact g.result.hears 0 _ (by omega)
  intro _
  rw [←h _ (by omega),show t+(d-63)=duration n+902 by omega,run_add]
  exact g.result.round.blank

theorem Ready.vertical (g : Ready x n u v) (l : n≤79) (t : Nat) :
    found x t ↔ u=v ∧ ∃k,t=duration n+anchor k := by
  by_cases r : t<duration n
  · exact ⟨fun h => (g.pre l r h).elim,fun ⟨_,_,e⟩ => by omega⟩
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt r)
  simp only [g.after,Nat.add_left_cancel_iff]

theorem Ready.spatial (g : Ready x n u v) (l : n≤79) (t : Nat) :
    detector.fires (run x t) ↔ u=v ∧ ∃k,t=duration n+anchor k := by
  constructor
  · intro h;exact (g.vertical l t).mp (confirmed h)
  rintro ⟨rfl,k,rfl⟩
  rw [run_add,g.result.spatial]
  exact ⟨k,rfl,by rw [still,answer,if_pos rfl]⟩

theorem Ready.forever (g : Ready x n u v) (h : u≠v) (t : Nat) :
    run x (duration n+(t+period)) sensor=run x (duration n+t) sensor := by
  rw [run_add x (duration n) (t+period),run_add x (duration n) t]
  have z := g.result.forever (k:=1) ⟨by decide,fun _ _ => rfl⟩
    (fun a => by rw [still,answer,if_neg h];decide) t
  rwa [Nat.mul_one] at z

end Rule30.HiddenTile.Holly.Home.Four
