import Rule30.BobbinRelayPageSwitch

/-!
At every boundary with a false running total the same generated
selector returns. A diagnostic can redirect the entire remaining
input at that time, with the past already executed. No part of
the remaining program has to be rewritten.
-/
namespace Rule30.ForwardLoom.Bobbin.Relay.Pages
open HiddenTile.Holly
open HiddenTile.Holly.Home
open HiddenTile.Holly.Home.Serial (Codebook Loaded)
open HiddenTile.Ivy.Fifo (Word)
open Recurrent (frame)
set_option Elab.async false
set_option maxRecDepth 5500
set_option maxHeartbeats 950000

def remaining (ds : List Cell) := (sequence ds).tail
def fresh (ds : List Cell) : Program := ⟨(false,false),(false,false),ds⟩
def station (x : Row) (k : Nat) := run x (Finite.clock (one k))
def testTime (k : Nat) := Finite.clock (one k)+59462
def redirect (x : Row) (k : Nat) (b : Bool) := Switch.switch (station x k) b

variable {s : Program} {ds : List Cell} {x : Row} {p q r b : Bool} {k n t : Nat}

theorem testDate (k : Nat) : testTime k=204061+278148*k := by
  unfold testTime Finite.clock one period;omega

theorem split (ds : List Cell) : sequence ds=swap::remaining ds := by cases ds <;> rfl

theorem rest (s : Program) (l : k≤s.data.length) :
    (tables s).drop (one k)=sequence (s.data.drop k) := by
  rw [tables,one,List.drop_succ_cons,List.drop_succ_cons]
  have h (v : List Cell) (le : k≤v.length) :
      (sequence v).drop (4*k)=sequence (v.drop k) := by
    clear l
    induction k generalizing v with
    | zero => rfl
    | succ k ih =>
      cases v with
      | nil => simp at le
      | cons d v =>
        rw [Nat.mul_succ,sequence,List.drop_succ_cons,List.drop_succ_cons,
          List.drop_succ_cons,List.drop_succ_cons,List.drop_succ_cons]
        exact ih _ (by simpa using le)
  exact h _ l

theorem available (l : k≤s.data.length) (u : total s (p && q) k=false) :
    Cycle (station (board s p q) k) (store (p && q) false) swap
      (Serial.tape (remaining (s.data.drop k))) := by
  have z := (entered s p q).after (k:=one k) (by rw [length];unfold one;omega)
  have a := (heads s (p && q) l).1
  rw [u,register] at a
  rw [a,rest s l,split,orbit,←run_add] at z
  exact z

theorem returned (l : k≤s.data.length) (u : total s (p && q) k=false) :
    run (board s p q) (testTime k) 4653=(!run (board s p q) 13 2562) := by
  rw [pin,testTime,run_add]
  exact Switch.raw (available l u)

theorem ordinary (l : k≤s.data.length) (u : total s (p && q) k=false) :
    redirect (board s p q) k (p && q)=run (board s p q) (testTime k) := by
  rw [testTime,run_add]
  exact Switch.identity (available l u)

theorem onlyOne (l : k≤s.data.length) (u : total s (p && q) k=false) (j : Int) :
    redirect (board s p q) k (!(p && q)) j≠run (board s p q) (testTime k) j ↔ j=4653 := by
  rw [testTime,run_add]
  exact Switch.change (available l u) j

theorem resumed (l : k≤s.data.length) (u : total s (p && q) k=false) (b : Bool) :
    Loaded (run (redirect (board s p q) k b) 10075)
      (remaining (s.data.drop k)) (store (!b) false) :=
  Switch.resume (available l u) b

theorem firstRead (ds : List Cell) (b : Bool) (k : Nat) :
    register (fresh ds) b (3+k)=Serial.value (remaining ds) (store (!b) false) k := by
  have h := feed (fresh ds) b (Nat.zero_le _) (k+1)
  rw [show one 0+(k+1)=3+k by unfold one;omega,List.drop_zero,split,
    show total (fresh ds) b 0=false by cases b <;> rfl,Serial.value,List.take_succ_cons,eval,pair] at h
  exact h

private theorem early (g : Loaded (run x 10075) (remaining ds) (store (!b) false)) (l : t<10075) :
    ¬found x t := by
  intro h
  let d := 11040-t
  have e : t+d=10075+965 := by unfold d;omega
  apply conflict (label (store (!b) false)) (d:=d) (by unfold d;omega)
  · intro j
    rw [←h _ (by unfold d;omega),←Nat.add_assoc,e,Nat.add_assoc,run_add,g.beat _ (.inl (by omega))]
  intro _
  rw [←h _ (by unfold d;omega),show t+(d-63)=10075+902 by unfold d;omega,run_add]
  exact g.blank

theorem late (h : Report (fresh ds) b t) : 204061+10075≤t := by
  obtain ⟨i,_,a,d⟩ := explains h
  have u : 0<i := by
    apply Decidable.byContradiction;intro v
    rw [show i=0 by omega,show total (fresh ds) b 0=false by cases b <;> rfl] at a
    contradiction
  unfold stamp markAt one anchor period at d
  split at d <;> omega

theorem suffix (g : Loaded (run x 10075) (remaining ds) (store (!b) false)) (t : Nat) :
    (found x t ↔ Report (fresh ds) b (204061+t)) ∧
    (detector.fires (run x t) ↔ Report (fresh ds) b (204061+t)) := by
  by_cases a : t<10075
  · have u := early g a
    have v : ¬Report (fresh ds) b (204061+t) := by intro h;have := late h;omega
    exact ⟨iff_of_false u v,iff_of_false (fun z => u (confirmed z)) v⟩
  have h := g.vertical (t-10075)
  have f := g.spatial (t-10075)
  rw [show found (run x 10075) (t-10075) ↔ found x t by
    simp only [found,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (show 10075≤t by omega)]] at h
  rw [←run_add,Nat.add_sub_of_le (by omega)] at f
  have e : (tables (fresh ds)).length=(remaining ds).length+3 := by
    rw [tables,fresh];simp only [split ds,List.length_cons]
  rw [h,f,and_self,Report,e]
  constructor
  · rintro ⟨i,l,u,v⟩
    exact ⟨3+i,by omega,by unfold anchor period at *;omega,(firstRead ds b i).trans v⟩
  rintro ⟨i,l,u,v⟩
  have q : 3≤i := by unfold anchor period at u;omega
  exact ⟨i-3,by omega,by unfold anchor period at *;omega,
    by rw [←firstRead,Nat.add_sub_of_le q,v]⟩

theorem addressControls (l : k≤s.data.length) (u : total s (p && q) k=false) (b : Bool) (t : Nat) :
    let z := redirect (board s p q) k b
    let v := fresh (s.data.drop k)
    (found z t ↔ Report v b (204061+t)) ∧
    (detector.fires (run z t) ↔ Report v b (204061+t)) :=
  suffix (resumed l u b) t

theorem reads (l : k≤s.data.length) (u : total s (p && q) k=false) (b : Bool) :
    detector.eventually (redirect (board s p q) k b) ↔
      true∈(s.data.drop k).map (select b) := by
  have a : answer (fresh (s.data.drop k)) b=true ↔ true∈(s.data.drop k).map (select b) := by
    cases b <;> simp [answer,Quad.Command.BobbinStation.Bank.Array.Source.answer,fresh,
      column,select,List.contains_iff_mem]
  rw [←a,←fires]
  constructor
  · rintro ⟨t,z⟩
    exact ⟨_,(addressControls l u b t).2.mp z⟩
  rintro ⟨t,z⟩
  have h := late z
  exact ⟨t-204061,(addressControls l u b _).2.mpr (by rw [Nat.add_sub_of_le (by omega)];exact z)⟩

end Rule30.ForwardLoom.Bobbin.Relay.Pages
