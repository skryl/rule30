import Rule30.WatchRail

/-!
A variable-length NAND stage. The old accumulator is at x+2 and
the complement of the command is at x. After 36d ticks the count
is zero or at least two. Thirty ticks later the accumulator is
again live, now at x+2-(15d+5).
-/
namespace Rule30.Watched.Control.Fifteen.Relay

open Store FeedRail

structure Stage where
  extra : Nat
  bit : Bool
  deriving DecidableEq, Repr

namespace Stage

def depth (s : Stage) := s.extra+5
def width (s : Stage) := 15*s.depth+5
def cut (s : Stage) := 36*s.depth
def duration (s : Stage) := s.cut+30
def trace (s : Stage) := bits (4*s.depth)++plan receive
def word (s : Stage) (w : Nat) := pack s.depth (unit s.bit w)
def rail (s : Stage) (p : Rail) := FeedRail.insert s.width (s.word 0) (FeedRail.rewind s.trace p)
def middle (s : Stage) (w : Nat) := arrival s.depth (unit s.bit w)
def result (s : Stage) (w : Nat) := output (s.middle w)
def compute (s : Stage) (q : Bool) := !(q && s.bit)

theorem length (s : Stage) : s.trace.length=s.duration := by
  rw [trace,List.length_append,size,receive_time,duration,cut];omega

theorem length_even (s : Stage) : s.trace.length%2=0 := by
  rw [length,duration,cut];omega

theorem old (s : Stage) (w : Nat) : s.word w >>> s.width=w <<< 1 := by
  rw [word,width,Nat.shiftRight_add,extract,unit,Nat.shiftRight_eq_div_pow,
    Nat.shiftLeft_eq]
  unfold command
  cases s.bit <;> simp <;> omega

theorem before (s : Stage) (w : Nat) : Match (s.word w) (s.word 0) s.width := by
  have p : Match (unit s.bit w) (unit s.bit 0) 5 := by
    apply Match.same
    rw [unit,unit,command]
    cases s.bit <;> simp <;> omega
  rw [word,word,width,Nat.add_comm]
  induction s.depth with
  | zero => exact p
  | succ n ih =>
    rw [pack,pack,Nat.mul_succ,←Nat.add_assoc]
    have z (a : Nat) : block a%2^(5+15*n+15)=block (a%2^(5+15*n)) := Cover.match_start true rfl
    have t : block (pack n (unit s.bit w))%2^(5+15*n+15)=block (pack n (unit s.bit 0))%2^(5+15*n+15) := by
      rw [z,z,ih.clip]
    intro i hi
    exact ((Match.same t) i hi).trans ((initial _ _) i hi).symm

def launch (s : Stage) (p : Rail) (w : Nat) :=
  shift s.width (build (s.rail p) (w <<< 1))

theorem point (s : Stage) (p : Rail) (w : Nat) :
    s.launch p w=build (FeedRail.rewind s.trace p) (s.word w) :=
  place _ (s.before w) (s.old w)

theorem split (s : Stage) (p : Rail) (w : Nat) :
    Gap (s.launch p w) s.cut (build (FeedRail.rewind (plan receive) p) (s.middle w)) := by
  rw [point,trace,chain]
  have z := journey (bits:=bits (4*s.depth)) (pass (unit s.bit w) s.depth).1
    (FeedRail.rewind (plan receive) p)
  rw [size,show 9*(4*s.depth)=s.cut by unfold cut;omega] at z
  exact z

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 6000 in
theorem receive_ok {q : Bool} {x : Nat} (h : Receiver x q) :
    Twelve.allowed (plan receive) x=true ∧
    (feed (plan receive) x).testBit 0=false ∧ Held (output x) q := by
  have a : (feed (plan receive) x >>> 1) <<< 1=feed (plan receive) x ∧
      Twelve.allowed (plan receive) x=true := by
    have t : Short.check 6 13 (fun i => Replay.fits i false) (plan receive) ⟨30,[pack 2 0]⟩=true ∧
        Short.check 6 13 (fun i => Replay.fits i true) (plan receive) ⟨20,[0xc46b0]⟩=true := by
      decide +kernel
    have v : Twelve.allowed (plan receive) x=true ∧ Replay.fits (feed (plan receive) x%2^13) q=true := by
      cases q
      · obtain ⟨y,rfl⟩ := h
        have m : pack 2 y%2^30=pack 2 0 := by
          change block (block y)%2^30=block (block 0)
          unfold block;omega
        exact Short.sound (x:=pack 2 y) (p:=⟨30,[pack 2 0]⟩) _ (List.mem_singleton.mpr m) t.1
      exact Short.sound (x:=x) (p:=⟨20,[0xc46b0]⟩) _ (List.mem_singleton.mpr h) t.2
    exact ⟨low (Replay.sound (initial _ _) v.2).1,v.1⟩
  refine ⟨a.2,?_,(h.load []).1⟩
  exact (congrArg (fun z : Nat => z.testBit 0) a.1).symm.trans (by simp [Nat.testBit_shiftLeft])

variable {w : Nat} {q : Bool}

theorem finish (s : Stage) (p : Rail) (h : Held w q) :
    Held (s.result w) (s.compute q) ∧
    Gap (s.launch p w) s.duration (build p (s.result w <<< 1)) := by
  obtain ⟨a,b,c⟩ := receive_ok (received h s.bit s.extra)
  have g := journey a p
  rw [receive_time,←low b] at g
  exact ⟨c,(s.split p w).trans g⟩

theorem fields (s : Stage) (p : Rail) (h : Held w q) :
    let x := s.launch p w
    let y := run x s.cut
    x ↑s.width=(!s.bit) ∧ x (↑s.width+1)=false ∧ x (↑s.width+2)=q ∧
    y 3=(q && s.bit) ∧ y 5=s.compute q ∧ run x s.duration 2=s.compute q := by
  have t : s.launch p w ↑s.width=(!s.bit) := by
    have v : s.word 0 >>> (15*s.depth)=unit s.bit 0 := extract _ _
    have a := congrArg (fun z : Nat => z.testBit 4) v
    simp only [Nat.testBit_shiftRight] at a
    rw [launch,shift,Int.sub_self,Control.center,rail,FeedRail.insert,if_pos (by unfold width;omega),
      show s.width-1-0=15*s.depth+4 by unfold width;omega,a]
    cases s.bit <;> rfl
  have a (j : Int) : s.launch p w (↑s.width+j)=build (s.rail p) (w <<< 1) j := by
    rw [launch,shift,show ↑s.width+j-↑s.width=j by omega]
  obtain ⟨m,n,_⟩ := physical (received h s.bit s.extra)
  obtain ⟨u,g⟩ := s.finish p h
  dsimp only
  rw [t,a,a,(s.split p w).eq,g.eq]
  change _ ∧ _ ∧ _ ∧ (s.middle w).testBit 2=_ ∧ (s.middle w).testBit 4=_ ∧ _
  rw [show (s.middle w).testBit 2=(q && s.bit) by simpa using m,
    show (s.middle w).testBit 4=s.compute q from n]
  refine ⟨rfl,?_,?_,rfl,rfl,?_⟩
  · rw [Control.edge];simp [Nat.testBit_shiftLeft]
  · change (w <<< 1).testBit 1=_
    simpa [Nat.testBit_shiftLeft] using h.value
  change (s.result w <<< 1).testBit 1=_
  simpa [Nat.testBit_shiftLeft] using u.value

end Stage
end Rule30.Watched.Control.Fifteen.Relay
