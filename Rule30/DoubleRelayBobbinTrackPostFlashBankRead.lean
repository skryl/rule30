import Rule30.DoubleRelayBobbinTrackPostFlashBankLoop

/-! Literal reads for both passes, including a consecutive pair of
ticks on the same moving ray. Each generated data bit goes into the
OR command before the next rank. -/
namespace Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
open Rotor.Front.Pair.Compass.Queue.Flare
set_option Elab.async false
set_option maxRecDepth 4096

variable {u v : Bits} {x y : Row} {p b d : Bool} {i n : Nat} {z : Nat → Bits}

private theorem taps (h : Penta.Splice.readyIn x p b d y) :
    run x 3 1=false ∧ run x 4 2=b ∧ run x 6 (-1)=false ∧ run x 6 0=b := by
  have j := (originalKey h).1.append
    (m:=8) (b:=Two.Feedback.Five.packet (Penta.Splice.state d)) h.data
  have r (t : Nat) (i : Int) (l : -19+↑t≤i) (z : i+↑t<8) :
      run x t i=(Packet.evolve (Penta.Drive.beginBits b (Penta.Splice.state d)) t).testBit
        (i+19-↑t).toNat := by
    have e := j.after t (m:=(i+19-↑t).toNat+1) (by omega)
    have q := e (i+19-↑t).toNat (by omega)
    rw [show (-19:Int)+↑t+↑(i+19-↑t).toNat=i by omega] at q
    exact q.symm
  rw [r 3 _ (by decide) (by decide),r 4 _ (by decide) (by decide),
    r 6 (-1) (by decide) (by decide),r 6 0 (by decide) (by decide)]
  cases b <;> cases d <;> decide +kernel

theorem linked (s : u.length=v.length) (h : i<v.length) :
    let j := pin v.length i
    trial u v (65*i+3) (j+1)=false ∧ trial u v (65*i+4) (j+2)=v[i] ∧
    trial u v (65*i+6) (j-1)=false ∧ trial u v (65*i+6) j=v[i] := by
  let w := splice u v (i+1)
  have a : w.length=v.length := length s _
  have g : w[i]'(by omega)=v[i] := by
    unfold w splice
    rw [List.getElem_append_left (by rw [List.length_take];omega),List.getElem_take]
  have k (t : Nat) (j : Int) (l : 3≤t) (e : t≤6) :
      trial u v (65*i+t) (pin v.length i+j)=run (atRank w i) t j := by
    have q := align w i t j
    rw [a] at q
    rw [trial,show passed (65*i+t)=i+1 by unfold passed;omega]
    exact q
  dsimp only
  rw [k _ _ (by decide) (by decide),k _ _ (by decide) (by decide),
      Int.sub_eq_add_neg,k _ _ (by decide) (by decide),
      ←Int.add_zero (pin v.length i),k _ _ (by decide) (by decide)]
  have q := taps (split w (i:=i) (by omega))
  rwa [g] at q

structure Visit (f : Nat → Row) (i : Nat) (j : Int) (a b d : Bool) : Prop where
  first : f (65*i+1) (j-1)=(!a)
  second : f (65*i+2) (j-1)=a
  neg : f (65*i+3) (j-2)=(!b)
  left : f (65*i+3) (j-1)=b
  low : f (65*i+3) (j+1)=false
  bit : f (65*i+3) (j+2)=b
  again : f (65*i+4) (j+2)=b
  fresh : f (65*i+6) (j-1)=false ∧ f (65*i+6) j=b
  command : f (65*i+13) (j-4)=(b || d)
  carry : f (65*i+65) (j-20)=(b || d)

theorem Book.read (g : Book n z) (r : Nat) (h : i<n) :
    Visit (movie n z r) i (pin n i+shift n r)
      ((z r)[i]'(by rwa [g])) ((z (r+1))[i]'(by rwa [g])) (((z (r+1)).take i).contains true) := by
  have s := (g r).trans (g (r+1)).symm
  have l : i<(z r).length := by rwa [g]
  have q : i<(z (r+1)).length := by rwa [g]
  obtain ⟨f,k⟩ := parents s l
  obtain ⟨a,b,_,d,e,v⟩ := children s q
  obtain ⟨w,x,y,u⟩ := linked s q
  have v' (t : Nat) (j : Int) (tl : t≤65) (lo : -20≤j) :
      movie n z r (65*i+t) (pin n i+shift n r+j)=
        trial (z r) (z (r+1)) (65*i+t) (pin (z (r+1)).length i+j) := by
    have m := wide n
    rw [movie,showAt,(g.holds r).read s _ _ (by unfold pin;omega),g (r+1),
      show pin n i+shift n r+j-shift n r=pin n i+j by omega]
  have u' := v' 6 0 (by decide) (by decide)
  rw [Int.add_zero,Int.add_zero] at u'
  constructor
  · rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide)];exact f
  · rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide)];exact k
  · rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide)];exact a
  · rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide)];exact b
  · rw [v' _ _ (by decide) (by decide)];exact w
  · rw [v' _ _ (by decide) (by decide)];exact d
  · rw [v' _ _ (by decide) (by decide)];exact x
  · rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide),u'];exact ⟨y,u⟩
  · rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide)];exact e
  rw [Int.sub_eq_add_neg,v' _ _ (by decide) (by decide)];exact v

theorem live (v : Bits) (r : Nat) (h : i<v.length) :
    Visit (fun t => run (row v) (period v.length*r+t)) i (pin v.length i+shift v.length r)
      v[i] v[i] ((v.take i).contains true) := by
  have g : Book v.length (fun _ => v) := fun _ => rfl
  rw [show (fun t => run (row v) (period v.length*r+t))=
    movie v.length (fun _ => v) r by funext t;exact (unedited v r t).symm]
  exact g.read r h

end Rule30.DoubleRelay.Bobbin.Track.Post.Flash.Bank
