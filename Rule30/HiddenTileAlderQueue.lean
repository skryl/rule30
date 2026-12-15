import Rule30.HiddenTileAlderVeto

/-! The occupied launches used by the gate are full Queue parses on
the active row. The comparison pairs their generated mark with
a late independent operand. -/
namespace Rule30.HiddenTile.Alder
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock precision)
open Flare.Retry (middle child input program)
open Reed (launchClock)
open Ruler (frame)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Birch (bottom tap12 Reads At noTrue)
variable {a b d : Bool} {x y : Row} {n j : Nat} {w : Word}

theorem Ready.tape (r : Ready x a b d y) (e : (launchClock a b).E+n=launch j w)
    (l : n≤395) (g : precision j w≤12) :
    (launchClock a b).parse (frame x (2*n)) j w=true := by
  let q := launchClock a b
  have v := (q.parsed e j w).mpr ⟨rfl,rfl⟩
  change q.parse _ _ _=_
  rw [Clock.parse,Clock.check,q.band] at v ⊢
  intro i p s
  have u := Int.lt_of_le_of_lt (Flare.Late.contained q g) p
  rw [show q.tap 12=↑(bottom a b) from tap12 a b] at u
  change i≤80 at s
  apply Eq.trans _ (v i p s)
  exact r.agree (2*n) (i+↑(2*n:Nat)) (by omega) (by omega)

theorem Ready.table (r : Ready x a b d y) (n : Nat) (l : n≤395) :
    (launchClock a b).table 1 (frame x (2*n))=[true] := by
  let q := launchClock a b
  have z : q.table 1 (q.row n)=[true] := q.rawRead (Reed.loaded a b) n
  apply Eq.trans _ z
  unfold Clock.table
  congr 1
  funext i
  have h : i.val<1 := i.isLt
  change frame (frame x (2*n)) 1 (80+1+↑i.val)=
    frame (frame (Reed.start a b) (2*n)) 1 (80+1+↑i.val)
  rw [←Ruler.add,←Ruler.add]
  exact r.agree _ _ (by omega) (by omega)

theorem Ready.start (r : Ready x a b d y) :
    Reads (launchClock a b) x 0 0 [a,b] :=
  ⟨r.tape rfl (by decide) (by change 9≤12;decide),r.table 0 (by decide)⟩

theorem Ready.write (r : Ready x a b d y) :
    Reads (launchClock a b) x (middle a) 3 [b] :=
  ⟨r.tape (Flare.Retry.secondAge 0 a b) (by cases a <;> decide) (by change 9≤12;decide),
    r.table _ (by cases a <;> decide)⟩

theorem Ready.read (r : Ready x a b d y) :
    Reads (launchClock a b) x (Flare.Retry.last a b) 6 (Flare.Retry.child b) :=
  ⟨r.tape (Flare.Retry.finalAge 0 a b) (by cases a <;> cases b <;> decide)
    (by cases b <;> decide),r.table _ (by cases a <;> cases b <;> decide)⟩

theorem Ready.moves (r : Ready x a b d y) (t : Nat) :
    let q := launchClock a b
    (q.RawMove [0,1] (frame x 0) t ↔ t=middle a) ∧
    (q.RawMove [0,1] (frame x (2*middle a)) t ↔ t=if b then 392 else 24) ∧
    ¬q.Mark 2 0 (frame x (2*middle a)) ∧
    (CTS.next (CTS.next (CTS.initial program (input a b)))).tape=Flare.Retry.child b := by
  refine ⟨(r.start.duration t).trans ?_,(r.write.duration t).trans ?_,?_,?_⟩
  · cases a <;> cases b <;> rfl
  · cases b <;> rfl
  · exact fun m => (by decide : ¬3/3%2=0) (r.write.mark.mp m).1
  cases a <;> cases b <;> rfl

theorem Ready.marks (r : Ready x a b d y) :
    ((launchClock a b).Mark 2 0 (frame x 0) ↔ a=true) ∧
    ((launchClock a b).Mark 2 0 (frame x (2*Flare.Retry.last a b)) ↔ b=true) := by
  refine ⟨r.start.mark.trans ?_,r.read.mark.trans ?_⟩
  · simp
  cases b <;> decide

theorem Ready.contact {t r : Nat} (g : Ready x a b d y)
    (h : Reads (launchClock a b) x n j (true::w))
    (u : Flare.Retry.Anchor.Duet.Site (launchClock a b) n j t ↑r)
    (l : t≤790) (z : r≤849) : At (launchClock a b) x n j w t r := by
  have p : t=2*n := u.1
  have e : run x t r=Flare.Key.polarity (launchClock a b) j :=
    (g.agree _ _ (by omega) (by omega)).trans u.2.2.1
  refine ⟨h,p,u.2.1,e,?_⟩
  have f : (fun i : Int => Mast.altered x t r (i+↑t))=
      Mast.flip (frame x (2*n)) ((launchClock a b).tap (j+1)) := by
    funext i
    rw [Mast.altered,Mast.flip,Mast.flip,frame,←p,u.2.1]
    simp only [Int.add_left_inj]
  rw [f]
  exact noTrue h.1

theorem Ready.initialSite (g : Ready x true b d y) :
    At (launchClock true b) x 0 0 [b] 0 77 :=
  g.contact g.start (Reed.initialSite b) (by decide) (by decide)

theorem Ready.writerSite (g : Ready x a true d y) :
    At (launchClock a true) x (middle a) 3 [] (Mast.writing a) (Mast.site a) :=
  g.contact g.write (Reed.writerSite a) (by cases a <;> decide) (by cases a <;> decide)

theorem Ready.childSite (g : Ready x a true d y) :
    At (launchClock a true) x (Flare.Retry.last a true) 6 [] (Mast.reading a) 849 :=
  g.contact g.read (Reed.childSite a) (by cases a <;> decide) (by decide)


theorem Ready.operands (r : Ready x a b d y) :
    run x 4849 (-2)=d ∧ run x 4849 2=b ∧ run x 4851 2=(!b) ∧
    run x 4852 1=(b ^^ d) := by
  have q := r.trial.2.2.1.bits
  rw [←run_add,←run_add] at q
  exact q

theorem Ready.report (r : Ready x a b d y) (z : Warm y) (t : Nat) (l : t<period) :
    detector.fires (run x t) ↔ t=4852 ∧
      ¬((launchClock a b).Mark 2 0 (frame x (2*Flare.Retry.last a b)) ↔ d=true) := by
  rw [r.trial.report z _ l,r.marks.2]
  cases b <;> cases d <;> simp

end Rule30.HiddenTile.Alder
