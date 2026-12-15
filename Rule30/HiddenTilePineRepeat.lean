import Rule30.HiddenTilePinePeriod

/-! Every later launch remains a physical tape read. On the live
constant feed an arbitrarily late single-cell veto switches every
subsequent register sample, including after further generated heads. -/
namespace Rule30.HiddenTile.Pine.Stream
open Fir (view view_run view_history Output)
open Rotor.Front.Pair.Compass.Queue
open Birch (At)
open Alder (change)

variable {x : Row} {f : Feed} {s : Bool} {k n d r : Nat}

theorem Aligned.ready (g : Aligned x f n s) (k : Nat) :
    Ready (stage x 0 k) (evolve f n s k ^^ (f (n+k)).1) (f (n+k)).2
      (view (view (supply f (n+k+1)) 7156) (0-7157)) := by
  have h := (g.after k).entry.ready
  rw [orbit,view_run,←run_add] at h
  have e : view (view (run x (elapsed k+5492)) (-7156*↑k)) (0-7157)=stage x 0 k := by
    funext i
    rw [stage,view,view,view]
    congr 1;unfold atSite;omega
  rwa [e] at h

theorem Aligned.nextBit (g : Aligned x f n s) (k : Nat) :
    let q := reader (f (n+k)).2
    let stageTime := 2*Flare.Retry.last false (f (n+k)).2
    run x (elapsed (k+1)) (-7156*↑(k+1))=true ↔
      (run x (elapsed k) (-7156*↑k) ^^ (f (n+k)).1)=true ∧
        q.Mark 3 2 (Ruler.frame (stage x 0 k) stageTime) := by
  dsimp only
  rw [g.signal,g.signal,(g.ready k).mark,evolve,update,Bool.and_eq_true]

def Reset (x : Row) (f : Feed) (n k d r : Nat) :=
  Aligned (view (editedRun x 0 k d r (elapsed (k+1))) (-7156*↑(k+1))) f (n+k+1) false

theorem reset (q : Output (Reed.history (stage x 0 k) d r 4323)
    false (view (view (supply f (n+k+1)) 7156) (0-7157))) :
    Reset x f n k d r := by
  rw [stage,view_history,←Alder.resume] at q
  rw [Reset,editedRun,rel,site,show elapsed (k+1)=elapsed k+5492+4323 by unfold elapsed;omega]
  constructor
  · have g := q.1
    simpa only [view,show atSite 0 k-7157+1= -7156*↑(k+1) by unfold atSite;omega,
      Int.add_zero] using g
  intro i l
  have p := q.2 (i+1) (by omega)
  simpa only [view,show atSite 0 k-7157+(i+1)= -7156*↑(k+1)+i by unfold atSite;omega,
    show (7156:Int)+(0-7157+(i+1))=i by omega] using p

theorem Aligned.occupied (g : Aligned x f n s) (e : (f (n+k)).2=true) :
    At (reader true) (stage x 0 k) 3 3 [] 6 72 ∧
    At (reader true) (stage x 0 k) 395 6 [] 790 849 ∧
    Reset x f n k 6 72 ∧ Reset x f n k 790 849 := by
  have p := g.ready k
  rw [e] at p
  exact ⟨p.writerSite,p.childSite,reset p.writer,reset p.child⟩

theorem Reset.continueAt (g : Reset x f n k d r) (l : d≤4323) (m : Nat) :
    Aligned (view (editedRun x 0 k d r (elapsed (k+1+m))) (-7156*↑(k+1+m))) f
      (n+k+1+m) (evolve f (n+k+1) false m) := by
  have q := g.after m
  rw [orbit,view_run,editedRun,←afterEdit _ _ _ (by unfold rel elapsed;omega),
    show elapsed (k+1)+elapsed m=elapsed (k+1+m) by unfold elapsed;omega] at q
  have v (z : Row) : view (view z (-7156*↑(k+1))) (-7156*↑m)=view z (-7156*↑(k+1+m)) := by
    funext i
    rw [view,view,view]
    congr 1;omega
  rw [v] at q
  exact q

def hold : Feed := fun _ => (false,true)

theorem stay (n k : Nat) (s : Bool) : evolve hold n s k=s := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [evolve,ih,update,hold]
    simp

theorem Reset.low {d r : Nat} (g : Reset x hold n k d r) (l : d≤4323) (m : Nat) :
    editedRun x 0 k d r (elapsed (k+1+m)) (-7156*↑(k+1+m))=false := by
  have h := (g.continueAt l m).1
  rwa [view,Int.add_zero,stay] at h

theorem consumed (g : Aligned x hold 0 s) (k : Nat) :
    At (reader true) (stage x 0 k) 3 3 [] 6 72 ∧
    At (reader true) (stage x 0 k) 395 6 [] 790 849 ∧
    ∀m,run x (elapsed (k+1+m)) (-7156*↑(k+1+m))=s ∧
      editedRun x 0 k 6 72 (elapsed (k+1+m)) (-7156*↑(k+1+m))=false ∧
      editedRun x 0 k 790 849 (elapsed (k+1+m)) (-7156*↑(k+1+m))=false := by
  obtain ⟨a,b,c,e⟩ := g.occupied (k:=k) rfl
  exact ⟨a,b,fun m => ⟨(g.signal _).trans (stay ..),c.low (by decide) m,e.low (by decide) m⟩⟩

theorem forever :
    ∃a d,∃l : 0<d,a+d≤bound 1 ∧
      ∀w,Aligned ((install hold a d l).row w) hold 0 (w.head?.getD false) :=
  recurring (n:=0) (p:=1) (f:=hold) ⟨by decide,fun _ _ => rfl⟩

end Rule30.HiddenTile.Pine.Stream
