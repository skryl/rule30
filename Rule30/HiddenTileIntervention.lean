import Rule30.HiddenTileCascadeAlarm

/-!
Two diagnostic copies of the stationary installation. Set just the
generated sum to zero, or just the later command bit to one. These
experiments leave the timing word and the other cells unchanged at
the intervention tick.
-/
namespace Rule30.HiddenTile.Watch
open Ruler (frame)
open Phase (transit)
open Cascade (set first firstWidth last lastWidth select)

def changeSum (n : Nat) (a b c s : Bool) :=
  set (run (board n a b c) (transit n+11)) 31 s

def force (n : Nat) (a b c : Bool) :=
  set (run (board n a b c) (transit n+23)) 28 true

theorem unchanged (n : Nat) (a b c : Bool) (u w : Nat) (eq : u+w=time n)
    (x : Row) (same : ∀ i : Int, i<↑w → x i=run (board n a b c) u i)
    (t : Nat) : Marker x t ↔ t=w := by
  have early (k : Nat) (hk : k≤w) (i : Int) (hi : i<0) :
      run x k i=run (board n a b c) (u+k) i := by
    rw [run_add]
    exact light_cone fun j _ l => same j (by omega)
  have ready : Marker x w := by
    intro i l r
    rw [early w (by omega) i r,eq]
    exact (unique n a b c _).mpr rfl i l r
  have stripe (k : Nat) (i : Int) (hi : i≤ -7) :
      run x (w+k) i=decide (i%2=1) := by
    induction k generalizing i with
    | zero =>
      rw [Nat.add_zero,early _ (by omega) _ (by omega),eq]
      exact (lower n a b c).stripe (shield n a b c) 0 i hi
    | succ k ih =>
      rw [←Nat.add_assoc,run,step,localRule,ih (i-1) (by omega),ih i hi]
      by_cases g : i%2=1
      · rw [decide_eq_true g,decide_eq_false (show (i-1)%2≠1 by omega),Bool.true_or]
        rfl
      rw [ih (i+1) (by omega),decide_eq_false g,decide_eq_true (show (i-1)%2=1 by omega),
        decide_eq_true (show (i+1)%2=1 by omega)]
      rfl
  constructor
  · intro h
    by_cases l : t≤w
    · have z : Marker (board n a b c) (u+t) := by
        intro i lo hi
        rw [←early t l i hi];exact h i lo hi
      have := (unique n a b c _).mp z
      omega
    exact False.elim (lock x w (fun k => stripe k (-7) (by decide)) ready t (by omega) h)
  rintro rfl;exact ready

theorem atSum (n : Nat) (a b c s : Bool) :
    ∃ p∈first (select a b s) c 0, Strip (changeSum n a b c s) 5 (firstWidth 0) p := by
  obtain ⟨z,w⟩ := Cascade.contact n a b c
  have v : Strip (frame (board n a b c) (transit n+9)) (3-↑(transit n+9)) 35
      (Cascade.raw a b c z) := by
    intro i hi
    rw [frame,show (3:Int)-↑(transit n+9)+↑i+↑(transit n+9)=3+↑i by omega,
      sample _ _ _ _ _ _ (by have := layout n;omega),show (3:Int)+↑i-30= -27+↑i by omega]
    exact w i hi
  have u : Strip (run (board n a b c) (transit n+11)) 5 31
      (tick (tick (Cascade.raw a b c z))) := by
    intro i hi
    have f := v.next.next i hi
    rw [frame,show (3:Int)-↑(transit n+9)+↑i+↑(transit n+9+1+1)=5+↑i by omega] at f
    exact f
  have q := u.trim (m:=31) (q:=tick (tick (Cascade.raw a b c z))%2^31) (by omega) rfl
  exact ⟨_,Cascade.enter a b c s z,Cascade.edit q 26 s⟩

theorem atWrite (n : Nat) (a b c s : Bool) :
    ∃ q∈first (select a b s) c 12, Strip (run (changeSum n a b c s) 12) 17 15 q := by
  obtain ⟨p,hp,w⟩ := atSum n a b c s
  have h := Cascade.arrive (Cascade.checkFirst _ _) hp w
  rw [show (5:Int)+↑(12:Nat)=17 by decide] at h
  exact h

theorem release {x : Row} {e : Bool} {p : Nat}
    (mem : p∈last e 0) (w : Strip x 17 15 p) : run x 9 26=e := by
  obtain ⟨q,hq,u⟩ := Cascade.arrive (Cascade.checkLast e) mem w
  have z := (u 0 (by decide)).trans (Cascade.output e q hq)
  rwa [show (17:Int)+↑(9:Nat)+↑(0:Nat)=26 by decide] at z

theorem testSum (n : Nat) (a b c s : Bool) :
    run (changeSum n a b c s) 12 28=select a b s ∧
    run (changeSum n a b c s) 21 26=(select a b s && !c) := by
  obtain ⟨q,hq,u⟩ := atWrite n a b c s
  obtain ⟨i,l,_⟩ := Cascade.joint _ _ _ hq
  have f := (u 11 (by decide)).trans i
  rw [show (17:Int)+↑(11:Nat)=28 by decide] at f
  rw [show 21=12+9 by decide,run_add]
  exact ⟨f,release l u⟩

theorem natural (n : Nat) (a b c : Bool) :
    changeSum n a b c (a ^^ b)=run (board n a b c) (transit n+11) := by
  funext i
  rw [changeSum,Cascade.set]
  split
  · subst i
    exact (sequence n a b c).2.1.symm
  rfl

theorem sumVerdict (n : Nat) (a b c s : Bool) (t : Nat) :
    detector.fires (run (changeSum n a b c s) t) ↔
      t=21 ∧ a=false ∧ b=true ∧ c=false ∧ s=true := by
  constructor
  · intro h
    have z := (fires _).mp h
    have m : Marker (changeSum n a b c s) t := by
      intro i l r
      rw [z i l (by omega),bit,if_pos (.inl r)]
    have e := (unchanged n a b c (transit n+11) 21 (by have := layout n;omega)
      _ (by intro i hi;rw [changeSum,Cascade.set,if_neg (by omega)]) t).mp m
    subst t
    have g := z 26 (by decide) (by decide)
    rw [(testSum _ _ _ _ _).2,bit,if_pos (.inr rfl)] at g
    simp only [select,Bool.and_eq_true,Bool.not_eq_true'] at g
    exact ⟨rfl,g.1.1.1,g.1.1.2,g.2,g.1.2⟩
  rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
  change detector.fires (run (changeSum n false true false (false ^^ true)) 21)
  rw [natural,←run_add,Watch.exact]
  exact ⟨by have := layout n;omega,rfl,rfl,rfl⟩

theorem atForce (n : Nat) (a b c : Bool) :
    ∃ q∈last (!c) 0, Strip (force n a b c) 17 15 q := by
  obtain ⟨q,hq,u⟩ := atWrite n a b c (a ^^ b)
  rw [natural,←run_add] at u
  exact ⟨_,(Cascade.joint _ _ _ hq).2.2,Cascade.edit u 11 true⟩

end Rule30.HiddenTile.Watch
