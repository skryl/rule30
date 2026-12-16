import Rule30.TagRelayVetoCone

/-! A local forced-pin contract. The 189-command return gives a common
western shadow even after the edit cone reaches the sensor. This lets
the same interventions work on either a finite or infinite script. -/
namespace Rule30.TagRelay.Veto.Prefix
open HiddenTile HiddenTile.Holly HiddenTile.Holly.Home
open Fir (view)
open Head (triple)
open QueueVeto (place trial)

def Switch (p : Gate) (i : Value) (v : Bool) (j : Value) : Prop :=
  ∀{x y},Radix.Station.Round x i p.control y →
    let w := run x 66987
    let z := Hub.replace w 1184 v
    Packet (run z 2550) y j ∧ ∀u,u≤2550 → run z u sensor=run w u sensor

def Enabled (r s : Nat) (a b : Bool) (k : Nat) (v c d : Bool) :=
  Switch (gate r s k) (reg r s a b k) v (reg r s c d (k+1))

variable {x y : Row} {i j : Value} {r s n k : Nat} {a b c d v : Bool}

private theorem shadow {p q : Phase} {w : Code} (h : cost w=189)
    (g : Held (view (run (Hub.replace (run x 66987) 1184 v) 93) 1134) (load w y) p)
    (e : Held (view (run x 67080) 1134) (load w y) q) :
    ∀u,u≤2550 → run (Hub.replace (run x 66987) 1184 v) u sensor=run (run x 66987) u sensor := by
  intro t l
  by_cases a : t≤93
  · apply light_cone
    intro m _ b
    rw [Hub.replace,if_neg (by unfold sensor at b;omega)]
  obtain ⟨u,rfl⟩ := Nat.exists_eq_add_of_le (show 93≤t by omega)
  have z := behind w (y:=y) g e (t:=u) (j:= -1984) (by rw [h];omega) (by rw [h];decide)
  rw [Fir.view_run,Fir.view_run,view,view] at z
  rw [run_add,run_add (run _ _),←run_add x 66987]
  exact z

theorem rotate (i : Value) (v : Bool) : Switch shift i v (Hub.shift i v) := by
  intro x y a
  have h : Toggle.Round x i Hub.first y := a
  exact ⟨h.write v,shadow (y:=y) (v:=v) Toggle.afterCost (h.landing v) h.landed⟩

theorem sample (m : Mode) (i : Value) (v : Bool) :
    Switch (contact m) i v (post m (Head.replaceFirst i v)) := by
  intro x y a
  refine ⟨write (m:=m) a v,?_⟩
  have g : Head.Round x i (path (test m) (back m)) y := a
  have z := (Toggle.emit (y:=load (back m).back y) (i:=Toggle.routeIn (test m) i) g.sent).read v
  have e : view (run (view (run x 66846) 1242) 141) (-60)=view (run x 66987) 1182 := by
    funext j;rw [Fir.view_run,←run_add,view,view,view]
    congr 1 <;> omega
  have u : Hub.replace (view (run x 66987) 1182) 2 v=
      view (Hub.replace (run x 66987) 1184 v) 1182 := by
    funext j;simp only [Hub.replace,view,show (1182:Int)+j=1184 ↔ j=2 by omega]
  have b (w : Row) : view (run (view w 1182) 93) (-48)=view (run w 93) 1134 := by
    funext j;rw [Fir.view_run,view,view,view]
    congr 1 <;> omega
  rw [e,u,b] at z
  exact shadow (y:=y) (v:=v) (back m).timing z g.landed

theorem first (r s : Nat) (a b v : Bool) : Enabled r s a b (place r) v v b := by
  have h := bounds r s
  rw [Enabled,gate,if_pos (Or.inl rfl),reg,if_pos (by omega),reg,if_neg (by omega),if_pos (by omega)]
  have u : triple b true v=Hub.shift (triple a b true) v := by cases a <;> cases b <;> cases v <;> rfl
  rw [u]
  exact @rotate _ _

theorem second (r s : Nat) (a b v : Bool) : Enabled r s a b (spare r s) v a v := by
  have h := bounds r s
  rw [Enabled,gate,if_pos (Or.inr rfl),reg,if_neg (by omega),if_pos (by omega),
    reg,if_neg (by omega),if_neg (by omega),if_pos (by unfold trial;omega)]
  have u : triple true a v=Hub.shift (triple b true a) v := by cases a <;> cases b <;> cases v <;> rfl
  rw [u]
  exact @rotate _ _

theorem generated (r s : Nat) (b v : Bool) : Enabled r s (!b) b (trial r s) v (!v) v := by
  rw [Enabled,selected,available,show trial r s+1=done r s+0 by rfl,reported]
  have e : cell (!v) v 0=post 1 (Head.replaceFirst (triple true (!b) b) v) := by
    cases b <;> cases v <;> rfl
  rw [e]
  exact @sample 1 _ _

theorem suppress (r s n : Nat) (b : Bool) :
    Enabled r s (!b) b (renew r s n) false false false := by
  rw [Enabled,renew,issued,tail,show (5*n+2)%5=2 by omega,reported,Nat.add_assoc,reported]
  have u : cell false false (5*n+2+1)=3 := by rw [cell];simp [alert]
  have a : cell (!b) b (5*n+2)=(if b then 4 else 5) := by cases b <;> rfl
  have q : post 4 (Head.replaceFirst (cell (!b) b (5*n+2)) false)=3 := by
    rw [a];cases b <;> rfl
  rw [u,←q]
  exact @sample 4 _ _

theorem Ready.changed (g : Ready x r s n a b) (e : Enabled r s a b k v c d) (l : k<n) :
    Stock.Change (run x 78) (script r s) n (triple a b true) k 66987
      (Stock.latch (run x 78) k v) (track r s a b c d k) := by
  have h := (Stock.Ready.atTurn g (Nat.le_of_lt l)).round l
  rw [labels] at h
  have q := e (y:=Stock.tape (script r s) n (k+1)) h
  refine ⟨g,l,by decide,?_,?_,?_,?_⟩
  · intro m z;rw [track,if_pos z,labels]
  · intro m z _
    rw [track,if_neg (by omega),track,if_neg (by omega)]
    exact (trace _ _ _ _ _).2.symm
  · rw [track,if_neg (by omega),Stock.latch,run_add (run x 78)]
    exact q.1
  rw [Stock.latch,run_add (run x 78)]
  exact q.2

end Rule30.TagRelay.Veto.Prefix
