import Rule30.HiddenTilePineJoin
import Rule30.HiddenTileMastSites

/-! The same calibrated two-tick reader works at every stage.
The comparison band, raw table and moving head cells are all
read from the actual stage on the evolving row. -/
namespace Rule30.HiddenTile.Pine
open Rotor.Front.Pair.Compass.Queue
open Fast (Clock precision)
open Flare.Retry (input)
open Ruler (frame)
open Rotor.Front.Pair.Compass.Pulse (Word)
open Birch (Reads At noTrue)

def reader (b : Bool) := Mast.launchClock false false b

variable {s b : Bool} {x y : Row} {n j : Nat} {w : Word}

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem tap (b : Bool) : (reader b).tap 12=45+↑(if b then 1 else 2 : Nat) := by
  apply (reader b).locate ((Mast.upper false false b).higher (if b then 1 else 2)) 12
  rw [show (reader b).P=2 from rfl]
  cases b <;> decide +kernel

theorem Ready.same (r : Ready x s b y) (t : Nat) (i : Int)
    (l : -4321+↑t≤i) (u : i+↑t<1665) :
    run x t i=run (Mast.start false false b) t i := by
  apply light_cone
  intro m p q
  rw [r _ (by omega),source,if_neg (by omega),low _ _ _ (by omega)]

theorem Ready.tape (r : Ready x s b y) (e : (reader b).E+n=launch j w)
    (l : n≤395) (g : precision j w≤12) :
    (reader b).parse (frame x (2*n)) j w=true := by
  let q := reader b
  have v := (q.parsed e j w).mpr ⟨rfl,rfl⟩
  change q.parse _ _ _=_
  rw [Clock.parse,Clock.check,q.band] at v ⊢
  intro i p f
  have u := Int.lt_of_le_of_lt (Flare.Late.contained q g) p
  rw [show q.tap 12=45+↑(if b then 1 else 2 : Nat) from tap b] at u
  change i≤80 at f
  apply Eq.trans _ (v i p f)
  exact r.same (2*n) (i+↑(2*n:Nat)) (by omega) (by omega)

theorem Ready.table (r : Ready x s b y) (n : Nat) (l : n≤395) :
    (reader b).table 1 (frame x (2*n))=[true] := by
  let q := reader b
  have z : q.table 1 (q.row n)=[true] := q.rawRead (Mast.loaded false false b) n
  apply Eq.trans _ z
  unfold Clock.table
  congr 1
  funext i
  have h : i.val<1 := i.isLt
  change frame (frame x (2*n)) 1 (80+1+↑i.val)=
    frame (frame (Mast.start false false b) (2*n)) 1 (80+1+↑i.val)
  rw [←Ruler.add,←Ruler.add]
  exact r.same _ _ (by omega) (by omega)

theorem Ready.start (r : Ready x s b y) :
    Reads (reader b) x 0 0 [false,b] :=
  ⟨r.tape rfl (by decide) (by change 9≤12;decide),r.table 0 (by decide)⟩

theorem Ready.write (r : Ready x s b y) :
    Reads (reader b) x 3 3 [b] :=
  ⟨r.tape (Flare.Retry.secondAge 0 false b) (by decide) (by change 9≤12;decide),
    r.table _ (by decide)⟩

theorem Ready.read (r : Ready x s b y) :
    Reads (reader b) x (Flare.Retry.last false b) 6 (Flare.Retry.child b) :=
  ⟨r.tape (Flare.Retry.finalAge 0 false b) (by cases b <;> decide)
    (by cases b <;> decide),r.table _ (by cases b <;> decide)⟩

theorem duration {q : Clock} (h : Reads q x n j (b::w)) (t : Nat) :
    q.RawMove [0,1,0] (frame x (2*n)) t ↔ t=cost Mast.program j b w := by
  have e : q.rawWait [0,1,0] (frame x (2*n)) j b w=cost Mast.program j b w := by
    rw [Fast.Clock.rawWait,show [0,1,0].sum=1 by rfl,h.2]
    change skip j b+2^(limit (j+3) w)*body
      (if b then Fast.fetchRaw (Fast.shape Mast.program) (Fast.raw Mast.program) j else [])=_
    rw [Fast.fetched]
    rfl
  constructor
  · rintro ⟨k,u,v,z,rfl⟩
    obtain ⟨rfl,g⟩ := Flare.Late.unique z h.1
    obtain ⟨rfl,rfl⟩ := List.cons.inj g
    exact e
  rintro rfl
  exact ⟨j,b,w,h.1,e.symm⟩

theorem command {q : Clock} (h : Reads q x n j w) :
    q.Mark 3 2 (frame x (2*n)) ↔ j/3%3=2 ∧ w.head?=some true := by
  constructor
  · rintro ⟨k,v,g,p⟩
    obtain ⟨rfl,rfl⟩ := Flare.Late.unique h.1 p
    exact ⟨g,rfl⟩
  rintro ⟨g,r⟩
  cases w with
  | nil => contradiction
  | cons u w =>
    have e : u=true := Option.some.inj r
    subst u
    exact ⟨j,w,g,h.1⟩

theorem Ready.moves (r : Ready x s b y) (t : Nat) :
    let q := reader b
    (q.RawMove [0,1,0] (frame x 0) t ↔ t=3) ∧
    (q.RawMove [0,1,0] (frame x 6) t ↔ t=if b then 392 else 24) ∧
    ¬q.Mark 3 2 (frame x 0) ∧ ¬q.Mark 3 2 (frame x 6) ∧
    (CTS.next (CTS.next (CTS.initial Mast.program (input false b)))).tape=Flare.Retry.child b := by
  refine ⟨(duration r.start t).trans ?_,(duration r.write t).trans ?_,?_,?_,?_⟩
  · cases b <;> rfl
  · cases b <;> rfl
  · exact fun m => (by decide : ¬0/3%3=2) ((command r.start).mp m).1
  · exact fun m => (by decide : ¬3/3%3=2) ((command r.write).mp m).1
  cases b <;> rfl

theorem Ready.mark (r : Ready x s b y) :
    (reader b).Mark 3 2 (frame x (2*Flare.Retry.last false b)) ↔ b=true := by
  rw [command r.read]
  cases b <;> decide

theorem Ready.contact {t r : Nat} (g : Ready x s b y)
    (h : Reads (reader b) x n j (true::w))
    (u : Flare.Retry.Anchor.Duet.Site (reader b) n j t ↑r)
    (l : t≤790) (z : r≤849) : At (reader b) x n j w t r := by
  have p : t=2*n := u.1
  have e : run x t r=Flare.Key.polarity (reader b) j :=
    (g.same _ _ (by omega) (by omega)).trans u.2.2.1
  refine ⟨h,p,u.2.1,e,?_⟩
  have f : (fun i : Int => Mast.altered x t r (i+↑t))=
      Mast.flip (frame x (2*n)) ((reader b).tap (j+1)) := by
    funext i
    rw [Mast.altered,Mast.flip,Mast.flip,frame,←p,u.2.1]
    simp only [Int.add_left_inj]
  rw [f]
  exact noTrue h.1

theorem Ready.writerSite (g : Ready x s true y) :
    At (reader true) x 3 3 [] 6 72 :=
  g.contact g.write (Mast.writerSite false false) (by decide) (by decide)

theorem Ready.childSite (g : Ready x s true y) :
    At (reader true) x 395 6 [] 790 849 :=
  g.contact g.read (Mast.childSite false false) (by decide) (by decide)

end Rule30.HiddenTile.Pine
