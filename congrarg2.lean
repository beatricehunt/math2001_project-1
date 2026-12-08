
#print congr
#print congrArg

theorem congrArg₂ { S T : Type } ( f : S → S → T ) { x1 y1 x2 y2 : S }
( hx : x1 = x2 ) ( hy : y1 = y2 )
: f x1 y1 = f x2 y2
:= by
  have h1: f x1 = f x2 := by
    apply congrArg
    exact hx
  have h2: f x1 y1 = f x2 y2 := by
    apply congr
    exact h1
    exact hy
  exact h2
