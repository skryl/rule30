import Rule30.CompassQueueFlareRejoinRead

/-! Both original clocks execute both generated continuations.
The two elapsed durations to the end of each branch are
determined by the complete raw command parses. -/
namespace Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
open Pulse (Word)
open Fast (Clock precision)
open Ruler (frame)

def delay (b : Bool) := if b then 512 else 1536

variable (m : Nat) (a b : Bool)

def resume (n : Nat) : Row :=
  fun i => run (contact m b) (2*n) (i+↑(ticks (input a))+↑(2*n:Nat))

theorem continued (n : Nat) :
    resume m a b n=frame (view m a b) ((reader m a).P*n) := by
  have shift (j : Nat) (i : Int) :
      run (view m a b) j i=run (contact m b) j (i+↑(ticks (input a))) := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [run,run,Rule30.step,Rule30.step,ih,ih,ih,
        show i-1+↑(ticks (input a))=i+↑(ticks (input a))-1 by omega,
        show i+1+↑(ticks (input a))=i+↑(ticks (input a))+1 by omega]
  funext i
  rw [resume,frame,show (reader m a).P=2 from rfl,shift,
    show i+↑(2*n:Nat)+↑(ticks (input a))=i+↑(ticks (input a))+↑(2*n:Nat) by omega]

theorem rest {j n : Nat} {u : Word} (h : precision j u≤18)
    (e : launch 9 (generated b)+n=launch j u) :
    (reader m a).parse (resume m a b n) j u=true := by
  rw [continued]
  have y : (reader m a).E+(ageAt a b+n)=launch j u := by
    rw [←Nat.add_assoc,ages,e]
  exact Late.transfer h (Late.propagated (equivalent m a b) n)
    (((reader m a).parsed y ..).mpr ⟨rfl,rfl⟩)

theorem secondRead :
    (reader m a).parse (resume m a b (delay b)) 12 [false]=true :=
  rest _ _ _ (by decide) (by cases b <;> decide)

theorem done :
    (reader m a).parse (resume m a b (delay b+12288)) 15 []=true :=
  rest _ _ _ (by decide) (by cases b <;> decide)

private theorem duration (q : Clock) (x : Row) (d : Bool) :
    q.rawWait [1,1,1,0] x 9 d [false]=delay d := by cases d <;> rfl

theorem firstMove (t : Nat) :
    (reader m a).RawMove [1,1,1,0] (view m a b) t ↔ t=delay b := by
  constructor
  · rintro ⟨j,d,u,p,rfl⟩
    obtain ⟨rfl,z⟩ := (only m a b j _).mp p
    obtain ⟨rfl,rfl⟩ := List.cons.inj z
    exact duration ..
  rintro rfl
  exact ⟨9,b,[false],complete m a b,(duration ..).symm⟩

theorem secondMove (t : Nat) :
    (reader m a).RawMove [1,1,1,0] (resume m a b (delay b)) t ↔ t=12288 := by
  constructor
  · rintro ⟨j,d,u,p,rfl⟩
    obtain ⟨rfl,z⟩ := Late.unique p (secondRead m a b)
    obtain ⟨rfl,rfl⟩ := List.cons.inj z
    rfl
  rintro rfl
  exact ⟨12,false,[],secondRead m a b,rfl⟩

theorem final (t : Nat) :
    ¬(reader m a).RawMove [1,1,1,0] (resume m a b (delay b+12288)) t :=
  Late.emptyStops (done m a b) _ _

theorem rejoin (i : Int) (h : i>(reader m a).tap 18) (n : Nat) :
    resume m a false (delay false+n) i=resume m a true (delay true+n) i := by
  have z : ageAt a false+(delay false+n)=ageAt a true+(delay true+n) := by
    rw [separation,show delay false=1536 from rfl,show delay true=512 from rfl]
    omega
  rw [continued,continued,Late.propagated (equivalent m a false) _ i h,
    Late.propagated (equivalent m a true) _ i h,z]

end Rule30.Rotor.Front.Pair.Compass.Queue.Flare.Rejoin
