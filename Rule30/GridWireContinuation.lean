import Rule30.GridWireFive

/-!
Two further literal inputs finish a five-bit operation on the same
column. The third and fifth outputs are two ticks apart. In the
controlled case, changing just the generated third output reverses
the fifth.
-/
namespace Rule30.Grid.Wire.Five
open Peres (Data index)
open Beat (load clock)

def put (m : Nat) (a : Tape) (w : Digits) :=
  Peres.put m a.p (fun i => if i=0 then a.e else if i=1 then a.f else w (i-2))

structure Packet (w : Digits) (m : Nat) (a : Tape) : Prop where
  base : Peres.Packet w m a.p
  e : w (index m+4)=a.e
  f : w (index m+5)=a.f

theorem literal (m : Nat) (a : Tape) (w : Digits) :
    Packet (put m a w) m a ∧ ∀ k,put m a w (index m+6+k)=w k := by
  unfold put
  obtain ⟨u,g⟩ := Peres.literal m a.p
    (fun i => if i=0 then a.e else if i=1 then a.f else w (i-2))
  refine ⟨⟨u,g 0,g 1⟩,?_⟩
  intro k
  rw [show index m+6+k=index m+4+(k+2) by omega,g]
  simp

theorem encoded {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a) :
    read (load w) (-↑(index m))=encode a := by
  have q (j : Nat) :
      load w (-↑(index m)-↑j)=(clock 0 (-↑(index m+j)) ^^ w (index m+j)) := by
    rw [show -↑(index m)-↑j=(-(↑(index m+j)):Int) by omega,Beat.literal]
  have g := q 4
  have e := q 5
  have y : index m%7=5 := by unfold index;omega
  rw [h.e,clock,show ((-↑(index m+4):Int)%7).toNat=5 by omega] at g
  rw [h.f,clock,show ((-↑(index m+5):Int)%7).toNat=4 by omega] at e
  rw [read,Peres.packet h.base]
  exact congrArg (fun z => Six.mk (Peres.initial a.p) z.1 z.2)
    (show (load w (-↑(index m)-4),load w (-↑(index m)-5))=(a.e,a.f) from
      Prod.ext (by simpa [Beat.bit] using g) (by simpa [Beat.bit] using e))

theorem continuous {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a) (n t : Nat) :
    read (run (load w) (28*n+t)) (-↑(index m)+↑(28*n+t:Nat))=
      drive (encode (turns a n)) 0 t := by
  have g : Register.above (load w) (-↑(index m)) 0 := (Beat.head h.base.first).2
  rw [transfer g (by unfold index;omega),encoded h,rounds]

theorem repeated {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a) (n : Nat) :
    read (run (load w) (28*n)) (-↑(index m)+↑(28*n:Nat))=encode (turns a n) :=
  continuous h n 0

theorem fixed {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a) (t : Nat) :
    read (run (load w) (112*m+t)) (↑t-5)=drive (encode (adjust a m)) 0 t := by
  have d := continuous h (4*m) t
  rw [show 28*(4*m)=112*m by omega,phase,
    show -↑(index m)+↑(112*m+t:Nat)=(↑t-5:Int) by unfold index;omega] at d
  exact d

theorem effect {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a) :
    run (load w) (index m+5) 1= !(a.p.c ^^ a.p.d ^^ (adjust a m).e) ∧
      run (load w) (index m+6) 1=result (adjust a m) := by
  have q := table (adjust a m)
  exact ⟨(congrArg Six.e (fixed h 10)).trans q.2.1,(congrArg Six.f (fixed h 11)).trans q.2.2⟩

theorem flip {x : Row} (h : (x 2 || x 3)=true) :
    run (DelayWord.replace x 1 (!x 1)) 2 1= !run x 2 1 := by
  rw [Head.pair,Head.pair]
  change (x (-1) ^^ ((x 2 || x 3) && !(x 0 ^^ !x 1)))=
    !(x (-1) ^^ ((x 2 || x 3) && !(x 0 ^^ x 1)))
  rw [h]
  exact (show ∀ a b c : Bool,(a ^^ (true && !(b ^^ !c)))=
    !(a ^^ (true && !(b ^^ c))) by decide) _ _ _

theorem feedback {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a)
    (g : (a.p.b || a.p.c)=true) :
    let y := run (load w) (index m+4)
    run (DelayWord.replace y 1 (!y 1)) 2 1= !result (adjust a m) := by
  obtain ⟨_,_,_,_,c,b⟩ := Peres.written h.base
  dsimp only
  rw [flip (by
    rw [c,b]
    exact (show ∀ u v : Bool,(u || v)=true → ((u ^^ v) || u)=true by decide) _ _ g),
    ←run_add,(effect h).2]

def alarm (x : Row) := ∃ t,Peres.called x t ∧ run x (t+6) 1=true

theorem detects {w : Digits} {m : Nat} {a : Tape} (h : Packet w m a) :
    alarm (load w) ↔ result (adjust a m)=true := by
  have p := Peres.first_pair h.base
  constructor
  · rintro ⟨t,g,r⟩
    rw [Peres.unique g p,(effect h).2] at r
    exact r
  exact fun e => ⟨_,p,(effect h).2.trans e⟩

theorem three (n : Nat) (b c d : Bool) (w : Digits) :
    alarm (load (put (2*n) ⟨⟨!b,!c,d⟩,false,false⟩ w)) ↔ b=true ∧ c=true ∧ d=true := by
  rw [detects (literal _ _ _).1,adjust,show decide (2*n%2=1)=false by
    rw [decide_eq_false_iff_not];omega]
  cases b <;> cases c <;> cases d <;> decide

theorem combined (n : Nat) (b d e f : Bool) (w : Digits) :
    let x := load (put (2*n) ⟨⟨b,true,d⟩,e,f⟩ w)
    run x (index (2*n)+4) 1=(d ^^ b) ∧
    run x (index (2*n)+6) 1=(f ^^ (e && !(d ^^ b))) := by
  have h := (literal (2*n) ⟨⟨b,true,d⟩,e,f⟩ w).1
  dsimp only
  rw [(Peres.written h.base).2.2.2.1,(effect h).2,adjust,
    show decide (2*n%2=1)=false by rw [decide_eq_false_iff_not];omega]
  cases b <;> cases d <;> cases e <;> cases f <;> decide

end Rule30.Grid.Wire.Five
