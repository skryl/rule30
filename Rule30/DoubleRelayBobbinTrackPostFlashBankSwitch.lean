import Rule30.DoubleRelayBobbinTrackPostFlashBankPulse

/-! A replacement on three generated sites at tick 3 implements any
new operand, leaving the entire unread western program intact. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Penta.Splice
open Two.Feedback Two.Feedback.Control
open Two.Feedback.Five (Held packet)
open Packet Stride Plan.Packed Routing Routing.Op
set_option Elab.async false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

variable {x y : Row} {p b d : Bool}

private def shortKey : Op := ⟨13,18,140453,10⟩

private theorem safe : shortKey.Safe := by
  constructor
  · decide
  · decide
  change ∀i : Fin 4,∀j : Fin 256,shortKey.guard i.val j.val=true
  decide +kernel

theorem originalKey (h : readyIn x p b d y) :
    Has x (-19) 19 (Five.code b) ∧
    LeftEq ((Dense.cmd (Five.code b)).turn x) (Penta.Splice.west p y) :=
  readied (Dense.shielded (q:=Five.code b)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) b)) h.base

def withBit (x : Row) (v : Bool) : Row := fun j => if j= -1 then v else x j

theorem assign (h : readyIn x p b d y) (v : Bool) :
    readyIn (withBit x v) p v d y := by
  obtain ⟨a,t⟩ := originalKey h
  have g : shortKey.Present (behind x) := by
    intro i l
    change i<18 at l
    have s := a.replace (m:=18) (b:=140453) (by decide)
      (by cases b <;> decide)
    change (140453:Nat).testBit i=x (-18+↑i-1)
    rw [show (-18:Int)+↑i-1= -19+↑i by omega,s i l]
  have k (j : Int) (l : j<0) :
      run x 13 (j+13-19)=run (withBit x v) 13 (j+13-19) := by
    have r := Routing.Op.shield safe g (y:=behind (withBit x v))
      (fun u z => by rw [behind,behind,withBit,if_neg (by omega)]) j l
    change run (fun i => x (i-1)) 13 (j+13-18)=
      run (fun i => withBit x v (i-1)) 13 (j+13-18) at r
    rwa [Recurrent.translate,Recurrent.translate,show j+13-18-1=j+13-19 by omega] at r
  have s := Dense.shielded (q:=Five.code v)
    ((show ∀z : Bool,Dense.safe (Five.code z)=true by decide +kernel) v)
  have w := Routing.Op.ready s (Penta.Splice.west p y)
  have key : (Dense.cmd (Five.code v)).Present (withBit x v) := by
    intro i l
    change i<19 at l
    change (Five.code v).testBit i=withBit x v (-19+↑i)
    by_cases z : i<18
    · rw [withBit,if_neg (by omega)]
      exact a.replace (m:=18) (b:=Five.code v) (by decide)
        (by cases b <;> cases v <;> decide) i z
    rw [show i=18 by omega,withBit,if_pos (by decide)]
    cases v <;> rfl
  constructor
  · intro i l
    apply recover s (n:=(-i).toNat) key w.1 _ i (by omega) l
    intro j _ q
    rw [w.2 _ q,←t _ q]
    exact (k _ q).symm
  intro i l
  rw [withBit,if_neg (by omega),h.data _ l]

def Traces (x : Row) (b : Bool) :=
    run x 1 (-1)=(!b) ∧ run x 2 (-1)=b ∧
    run x 3 (-2)=(!b) ∧ run x 3 (-1)=b ∧ run x 3 0=false ∧ run x 3 2=b

theorem trace (h : readyIn x p b d y) : Traces x b := by
  have j := (originalKey h).1.append (m:=8) (b:=packet (state d)) h.data
  have r (t : Nat) (i : Int) (l : -19+↑t≤i) (z : i+↑t<8) :
      run x t i=(evolve (Penta.Drive.beginBits b (state d)) t).testBit (i+19-↑t).toNat := by
    have e := j.after t (m:=(i+19-↑t).toNat+1) (by omega)
    have q := e (i+19-↑t).toNat (by omega)
    rw [show (-19:Int)+↑t+↑(i+19-↑t).toNat=i by omega] at q
    exact q.symm
  rw [Traces,r 1 _ (by decide) (by decide),r 2 _ (by decide) (by decide),
    r 3 (-2) (by decide) (by decide),r 3 (-1) (by decide) (by decide),
    r 3 0 (by decide) (by decide),r 3 2 (by decide) (by decide)]
  cases b <;> cases d <;> decide +kernel

/-- Overwrite exactly the redundant three-cell representation of the child. -/
def write (x : Row) (v : Bool) : Row := fun j =>
  if j= -2 then !v else if j= -1 ∨ j=2 then v else x j

theorem regenerate (h : readyIn x p b d y) (v : Bool) :
    write (run x 3) v=run (withBit x v) 3 := by
  obtain ⟨_,_,a,b',c,e⟩ := trace (assign h v)
  obtain ⟨_,_,_,_,f,_⟩ := trace h
  funext i
  rw [write]
  split
  · next q => rw [q,a]
  split
  · next q => rcases q with rfl|rfl <;> simp only [b',e]
  by_cases g : i< -4 ∨ 2<i
  · apply light_cone
    intro j l u
    rw [withBit,if_neg (by omega)]
  have q (k : Int) (l : k= -4 ∨ k= -3 ∨ k=1) : run x 3 k=run (withBit x v) 3 k := by
    have l1 := (originalKey h).1.append (m:=8) (b:=packet (state d)) h.data
    have l2 := (originalKey (assign h v)).1.append (m:=8) (b:=packet (state d)) h.data
    have m := l1.after 3 (m:=21) (by decide) (k+16).toNat (by omega)
    have n := l2.after 3 (m:=21) (by decide) (k+16).toNat (by omega)
    rw [show (-19:Int)+↑(3:Nat)+↑(k+16).toNat=k by omega] at m n
    rw [←m,←n]
    rcases l with rfl|rfl|rfl <;> cases b <;> cases v <;> cases d <;> decide +kernel
  by_cases z : i=0
  · rw [z,f,c]
  exact q _ (by omega)

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
