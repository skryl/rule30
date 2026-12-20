import Rule30.BobbinRelayLatchOrbit

/-!
A replacement at a single returning control changes all future
reports to those of the other branch, provided neither branch
has yet latched. No command in the remaining supply is changed.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Latch
open HiddenTile.Holly
open HiddenTile.Holly.Home
set_option Elab.async false

variable {s : Script} {j k n : Nat} {p q b : Bool} {f : Feed} {x : Row} {i : Value}

def instant (s : Script) (j : Nat) := 5525+switchAt s j
def change (s : Script) (p q : Bool) (j : Nat) (b : Bool) :=
  Pages.Switch.switch (orbit (run (board s p q) 5525) (elapsed s j+2)) b
def relabel (f : Feed) (n : Nat) : Feed := fun k => f (n+k)

theorem shifted (g : Aligned x f n i) : Aligned x (relabel f n) 0 i := by
  have e (k t : Nat) : build f (n+k) t=build (relabel f n) k t := by
    induction t generalizing k with
    | zero => rfl
    | succ t ih => rw [build,build,Nat.add_assoc,ih];rfl
  have a : supply f n=supply (relabel f n) 0 := by
    funext j
    rw [supply,supply,← Nat.add_zero n,e,Nat.add_zero n]
  rw [Aligned,←a]
  exact g

theorem exchange (e : hit s (p && q) j=false) (b : Bool) :
    Aligned (run (change s p q j b) 10075) (relabel (rail s) (elapsed s j+3))
      0 (Pages.store (!b) false) := by
  have h := (active s p q).stage (elapsed s j+2)
  rw [(atPin s _ j e).1,(atPin s _ j e).2] at h
  exact shifted (f:=rail s) (n:=elapsed s j+3) (Pages.Switch.resume h b)

theorem ordinary (e : hit s (p && q) j=false) :
    change s p q j (p && q)=run (board s p q) (instant s j) := by
  have h := (active s p q).stage (elapsed s j+2)
  rw [(atPin s _ j e).1,(atPin s _ j e).2] at h
  rw [instant,switchAt,run_add,run_add]
  exact Pages.Switch.identity h

theorem single (e : hit s (p && q) j=false) (u : Int) :
    change s p q j (!(p && q)) u≠run (board s p q) (instant s j) u ↔ u=4653 := by
  have h := (active s p q).stage (elapsed s j+2)
  rw [(atPin s _ j e).1,(atPin s _ j e).2] at h
  rw [instant,switchAt,run_add,run_add]
  exact Pages.Switch.change h u

private theorem excluded (g : Aligned (run x 10075) f 0 i) (l : k<10075) : ¬found x k := by
  intro h
  let d := 11040-k
  have a : k+d=10075+anchor 0 := by unfold d anchor;omega
  apply conflict (label i) (d:=d) (by unfold d;omega)
  · intro t
    rw [←h _ (by unfold d;omega),←Nat.add_assoc,a,Nat.add_assoc,run_add]
    exact g.hears 0 _ (by omega)
  intro _
  rw [←h _ (by unfold d;omega),show k+(d-63)=10075+(period*0+902) by unfold d;omega,run_add]
  exact g.blank 0

theorem suffix (e : hit s (p && q) j=false) (a : hit s b j=false) (t : Nat) :
    detector.fires (run (change s p q j b) t) ↔
      detector.fires (run (board s b true) (instant s j+t)) := by
  have u := exchange e b
  have v := exchange (p:=b) (q:=true) (j:=j) (s:=s) (by simpa using a) b
  rw [run_add,←ordinary (p:=b) (q:=true) (s:=s) (j:=j) (by simpa using a),Bool.and_true]
  by_cases l : t<10075
  · exact iff_of_false (fun h => excluded u l (confirmed h))
      (fun h => excluded v l (confirmed h))
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show 10075≤t by omega)
  rw [run_add,run_add (change s b true j b),u.detect,v.detect]

end Rule30.ForwardLoom.Bobbin.Relay.Latch
