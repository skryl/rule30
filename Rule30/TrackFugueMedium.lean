import Rule30.TrackFugueSource
import Rule30.Packet

/-! Three interchangeable 230-cell blocks. Each advances by one
column per tick and returns in the moving coordinates after twelve
ticks. Every bi-infinite sequence of blocks is valid. -/
namespace Rule30.TrackFugue
open HiddenTile.Ivy.Fifo (Word)
open Packet Plan.Packed
set_option Elab.async false
set_option maxHeartbeats 1200000

def bits (a : Bool) (t : Nat) : Nat :=
  if a then
    [0x21f887e21f887e21f887e21f8e203880e203887e21f887e21f887e21f8,
     0x3906e41b906e41b906e41b9069b826e09b826e41b906e41b906e41b906,
     0x7c51f147c51f147c51f147c57463d18f463d1f147c51f147c51f147c5,
     0x3436d0db436d0db436d0db4368b5a2d68b5a2d0db436d0db436d0db436,
     0xb292ca4b292ca4b292ca4b296ca5b296ca5b2ca4b292ca4b292ca4b29,
     0x3cf7f3dfcf7f3dfcf7f3dfcf793de4f793de4f3dfcf7f3dfcf7f3dfcf7,
     0x3880e203880e203880e203887e21f887e21f8e203880e203880e20388,
     0x26e09b826e09b826e09b826e41b906e41b9069b826e09b826e09b826e,
     0x23d18f463d18f463d18f463d1f147c51f147c57463d18f463d18f463d1,
     0x1a2d68b5a2d68b5a2d68b5a2d0db436d0db4368b5a2d68b5a2d68b5a2d,
     0x25b296ca5b296ca5b296ca5b2ca4b292ca4b296ca5b296ca5b296ca5b2,
     0x1e4f793de4f793de4f793de4f3dfcf7f3dfcf793de4f793de4f793de4f][t%12]!
  else
    [0x3887e3887e3887e3880e203887e21f887e21f8e21f8e21f8e21f8e21f8,
     0x26e41a6e41a6e41a6e09b826e41b906e41b9069b9069b9069b9069b906,
     0x1d1f15d1f15d1f15d18f463d1f147c51f147c5747c5747c5747c5747c5,
     0x22d0da2d0da2d0da2d68b5a2d0db436d0db4368b4368b4368b4368b436,
     0x1b2ca5b2ca5b2ca5b296ca5b2ca4b292ca4b296cb296cb296cb296cb29,
     0x24f3de4f3de4f3de4f793de4f3dfcf7f3dfcf793cf793cf793cf793cf7,
     0x1f8e21f8e21f8e21f887e21f8e203880e203887e3887e3887e3887e388,
     0x1069b9069b9069b906e41b9069b826e09b826e41a6e41a6e41a6e41a6e,
     0x3c5747c5747c5747c51f147c57463d18f463d1f15d1f15d1f15d1f15d1,
     0x368b4368b4368b436d0db4368b5a2d68b5a2d0da2d0da2d0da2d0da2d,
     0x3296cb296cb296cb292ca4b296ca5b296ca5b2ca5b2ca5b2ca5b2ca5b2,
     0xf793cf793cf793cf7f3dfcf793de4f793de4f3de4f3de4f3de4f3de4f][t%12]!

def stopBits (t : Nat) : Nat :=
    [0x21f887e21f887e3887e3887e21f8e21f8e21f8e21f8e21f8e21f8e21f8,
     0x3906e41b906e41a6e41a6e41b9069b9069b9069b9069b9069b9069b906,
     0x7c51f147c51f15d1f15d1f147c5747c5747c5747c5747c5747c5747c5,
     0x3436d0db436d0da2d0da2d0db4368b4368b4368b4368b4368b4368b436,
     0xb292ca4b292ca5b2ca5b2ca4b296cb296cb296cb296cb296cb296cb29,
     0x3cf7f3dfcf7f3de4f3de4f3dfcf793cf793cf793cf793cf793cf793cf7,
     0x3880e203880e21f8e21f8e203887e3887e3887e3887e3887e3887e388,
     0x26e09b826e09b9069b9069b826e41a6e41a6e41a6e41a6e41a6e41a6e,
     0x23d18f463d18f47c5747c57463d1f15d1f15d1f15d1f15d1f15d1f15d1,
     0x1a2d68b5a2d68b4368b4368b5a2d0da2d0da2d0da2d0da2d0da2d0da2d,
     0x25b296ca5b296cb296cb296ca5b2ca5b2ca5b2ca5b2ca5b2ca5b2ca5b2,
     0x1e4f793de4f793cf793cf793de4f3de4f3de4f3de4f3de4f3de4f3de4f][t%12]!

def signal : Option Bool → Nat → Nat
  | none => stopBits
  | some a => bits a

theorem periodic (a : Option Bool) (t : Nat) : signal a (t+12)=signal a t := by
  cases a <;> simp only [signal,bits,stopBits,show (t+12)%12=t%12 by omega]

theorem wrapped (a : Option Bool) (t : Nat) : signal a (t%12)=signal a t := by
  cases a <;> simp only [signal,bits,stopBits,Nat.mod_mod]

private theorem fits (a b : Option Bool) (t : Fin 12) :
    agree 230 (evolve (join 1 230 (signal a t.val) (signal b t.val)) 1)
      (signal a (t.val+1))=true := by
  cases a <;> cases b <;> decide +revert +kernel

theorem tick (a b : Option Bool) (t : Nat) :
    agree 230 (evolve (join 1 230 (signal a t) (signal b t)) 1) (signal a (t+1))=true := by
  have h := fits a b ⟨t%12,by omega⟩
  dsimp only at h
  rw [wrapped,wrapped,←wrapped a (t%12+1),show (t%12+1)%12=(t+1)%12 by omega,wrapped] at h
  exact h

abbrev Field := Int → Option Bool
def plane (f : Field) : Row := fun k => (signal (f (k/230)) 0).testBit (k%230).toNat
def origin (j : Int) (t : Nat) := 230*j+↑t

theorem block (f : Field) (t : Nat) (j : Int) :
    Has (run (plane f) t) (origin j t) 230 (signal (f j) t) := by
  induction t generalizing j with
  | zero =>
    intro k l
    rw [run,plane,show (origin j 0+(k:Int))/230=j by unfold origin;omega,
      show ((origin j 0+↑k)%230).toNat=k by unfold origin;omega]
  | succ t ih =>
    have a := ih j
    have b := ih (j+1)
    rw [show origin (j+1) t=origin j t+↑(230:Nat) by unfold origin;omega] at b
    have h := ((a.append b).after (m:=230) 1 (by decide)).replace (m:=230)
      (by decide) (tick _ _ _)
    rw [show origin j t+↑(1:Nat)=origin j (t+1) by unfold origin;omega] at h
    exact h

theorem sample (f : Field) (t : Nat) (z : Int) :
    run (plane f) t (z+↑t)=(signal (f (z/230)) t).testBit (z%230).toNat := by
  have h := block f t (z/230) (z%230).toNat (by omega)
  rw [show origin (z/230) t+↑(z%230).toNat=z+↑t by unfold origin;omega] at h
  exact h.symm

theorem returnAll (f : Field) (t : Nat) (s : Int) :
    run (plane f) (t+12) (s+12)=run (plane f) t s := by
  have a := sample f (t+12) (s-t)
  have b := sample f t (s-t)
  rw [periodic,show s-↑t+↑(t+12:Nat)=s+12 by omega] at a
  rw [Int.sub_add_cancel] at b
  exact a.trans b.symm

end Rule30.TrackFugue
