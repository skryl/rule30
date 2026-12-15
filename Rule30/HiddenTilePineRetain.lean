import Rule30.HiddenTilePineSeed

/-! The initial writer and its child can each determine every
subsequent selector, while new occupied writers and children keep
occurring. -/
namespace Rule30.HiddenTile.Pine.Stream
open Fir (view view_run)
open Reed (history)
open Birch (At)

variable {x : Row} {f : Feed} {s b : Bool} {a d : Nat}

theorem Launch.selector (g : Launch x hold s b) (k : Nat) :
    run x (4323+elapsed k) (1-7156*↑k)=(s && b) := by
  have p := g.active.signal k
  rwa [view_run,←run_add,view,show 1+ -7156*↑k=1-7156*↑k by omega,stay] at p

theorem Launch.erase (g : Launch x hold s true) (k : Nat) :
    history x 6 72 (4323+elapsed k) (1-7156*↑k)=false ∧
    history x 790 849 (4323+elapsed k) (1-7156*↑k)=false := by
  have p := g.writer.signal k
  have q := g.child.signal k
  rw [view_run,view,show 1+ -7156*↑k=1-7156*↑k by omega,stay] at p q
  rw [Birch.editResume _ _ _ _ _ (by decide),Birch.editResume _ _ _ _ _ (by decide)]
  exact ⟨p,q⟩

theorem Launch.contacts (g : Launch x hold s b) (k : Nat) :
    let y := stage (view (run x 4323) 1) 0 k
    At (reader true) y 3 3 [] 6 72 ∧ At (reader true) y 395 6 [] 790 849 :=
  ⟨(consumed g.active k).1,(consumed g.active k).2.1⟩

theorem high {l : 0<d} (i : Int) (h : 4340≤i) :
    (encode f a d l).row [s,b] i=false := by
  rw [Encoding.row]
  simp only [encode,List.length_ofFn]
  rw [if_neg (by omega),dif_neg (by omega)]
  simp [Period.read]

theorem single {l : 0<d} (g : ∀s b,Launch ((encode f a d l).row [s,b]) f s b)
    (s : Bool) :
    Mast.flip ((encode f a d l).row [s,false]) 66=(encode f a d l).row [s,true] := by
  funext i
  rw [Mast.flip]
  by_cases h : i<4340
  · rw [g _ _ i h,g _ _ i h,source,source]
    by_cases w : i< -4321
    · rw [if_pos w,if_pos w,if_neg (by omega)]
    rw [if_neg w,if_neg w]
    by_cases e : i<1665
    · rw [low _ _ _ e,low _ _ _ e]
      exact congrFun (Mast.oneBit false false) _
    rw [if_neg (by omega),Pine.high _ _ _ (by omega),Pine.high _ _ _ (by omega)]
  rw [if_neg (by omega),high _ (by omega),high _ (by omega)]

theorem memory :
    ∃a d,∃l : 0<d,a+d≤range 1 ∧
      (∀s b,Launch ((encode hold a d l).row [s,b]) hold s b) ∧
      ∀s,Mast.flip ((encode hold a d l).row [s,false]) 66=
        (encode hold a d l).row [s,true] := by
  obtain ⟨a,d,l,h,g⟩ := seeded (n:=0) (p:=1) (f:=hold) ⟨by decide,fun _ _ => rfl⟩
  exact ⟨a,d,l,h,g,single g⟩

end Rule30.HiddenTile.Pine.Stream
