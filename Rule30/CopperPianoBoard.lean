import Rule30.CopperPianoDelay

/-! Translation changes only the cable length to the fixed station. The patch and the two periodic exteriors are unchanged. -/
namespace Rule30.Copper.Piano
open DoubleRelay.Bobbin
open Rotor.Front.Pair.Compass
open Queue.Binary (age body parse elapsed Move)
open Queue.Fast (Clock shape)
open Queue.Flare.Focus.Path (state live plus successor)
open Queue.Tower.Sentry.Canal hiding extra
open Pulse (Word)
open Ruler (frame)
open Track.Latch (initial seed table Emitter)
open GuardFork (Socket)
open Track (Lane Sym)
open Track.Mirror (X Y Letter extra)
open Track.Latch.Script (alphabet controller)
open CopperGuard.Two (hitAt)
open Track (Triple High)

set_option Elab.async false
set_option maxRecDepth 6200

variable (q : Socket) (u : Word)

def base := Chant.stationAt q-41*↑(links q)
def port : Int := 32+41*↑(links q)
def board := place (Chant.seed q u) (base q)
def offset := base q-Chant.base q

def encoding (f : Word → Socket) : Encoding where
  left := wall
  right := ⟨[false],by decide⟩
  start v := (Chant.encoding (f v)).start v-offset (f v)
  data v := (Chant.encoding (f v)).data v

theorem translateBy (t : Nat) (i : Int) :
    run (board q u) t i=run (Chant.board q u) t (offset q+i) := by
  rw [board,Chant.board,translate,translate,offset,show Chant.base q+(base q-Chant.base q+i)
    =base q+i by omega]

theorem position : offset q+port q=Chant.port q := by
  unfold offset port base Chant.base Chant.port
  omega

theorem mounted (f : Word → Socket) : (encoding f).row u=board (f u) u := by
  funext i
  rw [show board (f u) u i=Chant.board (f u) u (offset (f u)+i) from
      translateBy (f u) u 0 i,←Chant.installed,Encoding.row,Encoding.row]
  dsimp only [encoding]
  simp only [show (i<(Chant.encoding (f u)).start u-offset (f u))=
    (offset (f u)+i<(Chant.encoding (f u)).start u) by apply propext;omega,
    show (Chant.encoding (f u)).start u-offset (f u)-i=
    (Chant.encoding (f u)).start u-(offset (f u)+i) by omega,
    show i-((Chant.encoding (f u)).start u-offset (f u))=
    offset (f u)+i-(Chant.encoding (f u)).start u by omega]
  rfl

variable {q u}
theorem report (a : Ready q u) : Watched.Control.First (board q u) (due q) := by
  have p := Chant.panel q u
  have v := Chant.trigger q u
  rw [front a] at v
  have f := (announce p (clean p.1 (reserve a)) v).1
  exact ⟨(hitAt ..).mpr f.1,fun i h z => f.2 i h ((hitAt ..).mp z)⟩

theorem silent (a : q.tick+1<links q)
    (h : run (Chant.board q u) q.tick (Chant.port q)=false) (t : Nat) :
    ¬Watched.alarm.fires (run (board q u) t) := by
  have p := Chant.panel q u
  have v := Chant.trigger q u
  rw [h] at v
  intro y
  have g := (hitAt _ _ _).mp y
  by_cases l : t<q.tick+1
  · obtain ⟨_,_,_,r⟩ := clean p.1 a
    exact r t l g
  rw [show t=q.tick+1+(t-(q.tick+1)) by omega,run_add] at g
  exact (p.block v).1 _ _ g

end Rule30.Copper.Piano
